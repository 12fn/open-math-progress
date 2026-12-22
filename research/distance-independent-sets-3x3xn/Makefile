.NOTPARALLEL:
.PHONY: check lean all terms coefficients
PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE = 1
ELL ?= 7
N ?= 12
all: check lean
check:
	$(PYTHON) check.py
	$(PYTHON) identity.py
	$(PYTHON) mod3.py
	$(PYTHON) manuscript.py
	$(PYTHON) samples.py
	$(PYTHON) mutate.py
lean:
	bash lean/run.sh
terms:
	$(PYTHON) sequence.py $(ELL) $(N)
coefficients:
	$(PYTHON) sequence.py $(ELL)
