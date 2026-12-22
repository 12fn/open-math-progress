#!/bin/bash
set -eu
export PYTHONPATH="deps${PYTHONPATH:+:$PYTHONPATH}"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python check.py
python congruence_check.py
python auxiliary_check.py
python audit_counts.py
python movies.py
python lee_check.py
python overlap.py
python mutate.py
