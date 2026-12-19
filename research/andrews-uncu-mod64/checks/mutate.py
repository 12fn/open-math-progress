"""Each mutation must be rejected by the same verifier that accepts the original."""
from pathlib import Path
import check_small
import check_large
import check_literal


def test(checker, name, changes):
    original = Path(__file__).with_name(name).read_bytes()
    checker.verify(original)
    for label, change in changes:
        bad = change(original)
        if bad == original:
            raise RuntimeError('ineffective mutation')
        try:
            checker.verify(bad)
        except ValueError as exc:
            print(name, label, 'rejected:', exc)
        else:
            raise RuntimeError('accepted ' + label)


def corrupt_sum(s):
    rows = s.splitlines()
    # Increase the final Hecke sum by 64, keeping the predicted congruence.
    pre, c = rows[-1].rsplit(b' ', 1)
    rows[-1] = pre + b' ' + str(int(c)+64).encode()
    return b'\n'.join(rows)+b'\n'


if __name__ == '__main__':
    test(check_small, 'small.txt', [
        ('coefficient', lambda s: s.replace(b'A 1 2\n', b'A 1 3\n')),
        ('sum + 64', corrupt_sum), ('extra record', lambda s: s+b'X\n')])
    test(check_large, 'large.bin', [
        ('final bit', lambda s: s[:-1] + bytes([s[-1] ^ 1])),
        ('noncanonical', lambda s: bytes([65])+s[1:]),
        ('truncation', lambda s: s[:-1])])
    test(check_literal, 'literal.txt', [
        ('wrong total', lambda s: s.replace(b'22 118 ', b'22 128 ')),
        ('missing case', lambda s: s.split(b'42 1768 ')[0])])
