#!/usr/bin/env python3
"""Check complete stage logs and summarize uniformly sampled core buckets."""

import csv
import math
import re
import statistics
import sys
from collections import Counter
from pathlib import Path

BUCKETS = set(range(512))


def required(condition, message):
    if not condition:
        raise RuntimeError(message)


def bucket_notes(directory, expected):
    directory = Path(directory)
    paths = {int(path.stem): path for path in directory.glob('*.done')}
    required(set(paths) == expected, f'{directory} bucket coverage differs: {set(paths) ^ expected}')
    result = []
    for bucket, path in sorted(paths.items()):
        data = path.read_text().split()
        required(int(data[0]) == bucket, f'{path} contains a different bucket ID')
        required((directory / f'{bucket}.bin').is_file(), f'{path} has no data file')
        result.append(data)
    return result


def hist(fields):
    return Counter({int(score): int(count)
                    for score, count in (field.split('=') for field in fields)})


def parse_join(fields):
    split = next((i for i, field in enumerate(fields) if '=' in field), len(fields))
    base = fields[:split]
    if len(base) == 12:
        base += ['0', base[9]]
    values = [int(x) for x in base[:10]] + [float(x) for x in base[10:12]] + [int(x) for x in base[12:]]
    scores = hist(fields[split:])
    required(sum(scores.values()) == values[13] <= values[9], f'bad join counts in bucket {base[0]}')
    return values, scores


def summarize(flags, hits, table, log, selected, extra=None):
    fn = Path(flags)
    flag_count = int((fn / 'complete').read_text())
    prep = bucket_notes(fn, set(range(flag_count)))
    if extra:
        supplement = Path(extra)
        more_count = int((supplement / 'complete').read_text())
        prep += bucket_notes(supplement, set(range(more_count)))
    joins = [parse_join(fields) for fields in bucket_notes(hits, selected)]
    tables = bucket_notes(table, BUCKETS)
    raw_hist, class_hist = Counter(), Counter()
    for base, scores in joins:
        raw_hist.update(scores)
    for fields in tables:
        scores = hist(fields[4:])
        required(sum(scores.values()) == int(fields[2]), f'bad table count in bucket {fields[0]}')
        class_hist.update(scores)
    if len(selected) == 512:
        required(sum(int(row[2]) for row in prep) == sum(base[1] for base, _ in joins),
                 'raw flag totals disagree')
    required(sum(int(row[1]) for row in tables) == sum(base[13] for base, _ in joins),
             'raw hit totals disagree')
    required(all(class_hist[s] <= raw_hist[s] for s in class_hist), 'histogram gains while deduplicating')

    with open(log, 'w', newline='') as file:
        writer = csv.writer(file)
        writer.writerow(['core_bucket', 'raw_flags', 'input_hash', 'unique_flags', 'cores',
                         'largest_core', 'pairs', 'patterns', 'grids', 'hits', 'setup_s',
                         'elapsed_s', 'omitted_pairs', 'emitted', 'raw_histogram'])
        for base, scores in joins:
            writer.writerow([*base, ' '.join(f'{k}={v}' for k, v in sorted(scores.items()))])
    with open(f'{log}.table.csv', 'w', newline='') as file:
        writer = csv.writer(file)
        writer.writerow(['class_bucket', 'raw_hits', 'classes', 'class_hash', 'histogram'])
        for row in tables:
            writer.writerow([*row[:4], ' '.join(row[4:])])

    totals = [sum(base[i] for base, _ in joins) for i in range(14)]
    print(f'core buckets {len(selected)}/512; class buckets {len(tables)}/512')
    print(f'flags {totals[1]:,} raw, {totals[3]:,} unique; '
          f'cores {totals[4]:,}; pairs {totals[6]:,}; omitted pairs {totals[12]:,}')
    print(f'elapsed {totals[11]:.3f} s; scored completions {totals[9]:,}; '
          f'emitted {totals[13]:,}; raw histogram {dict(sorted(raw_hist.items()))}; '
          f'class histogram {dict(sorted(class_hist.items()))}')
    if len(selected) < 512:
        f = 512 / len(selected)
        for index, label in ((1, 'raw flags'), (4, 'cores'), (6, 'side pairs'),
                             (11, 'seconds'), (13, 'emitted completions')):
            values = [base[index] for base, _ in joins]
            stderr = 512 * statistics.stdev(values) / math.sqrt(len(selected)) if len(selected) > 1 else 0
            stderr *= math.sqrt((512 - len(selected)) / 511)
            print(f'projected {label}: {totals[index] * f:,.1f} '
                  f'(sampling standard error {stderr:,.1f}; observed {min(values):,.2f}–{max(values):,.2f})')
        print(f'sampled raw score-225 completions {raw_hist[225]:,}; '
              f'sampled distinct score-225 classes {class_hist[225]:,}')


if __name__ == '__main__':
    flags, hits, table, log, ids, *extra = sys.argv[1:]
    selected = BUCKETS if ids == 'all' else {int(i) for i in ids.split()}
    required(selected and selected <= BUCKETS, 'invalid bucket selection')
    summarize(flags, hits, table, log, selected, extra[0] if extra else None)
