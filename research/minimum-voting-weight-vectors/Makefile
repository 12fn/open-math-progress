.PHONY: check formal verify search
check:
	python3 -B check20.py
	python3 -B mutate20.py
	python3 -B check.py
	python3 -B mutate.py
	python3 -B extras.py

formal:
	python3 -B lean/test.py

verify: check formal

search:
	python3 -B discover.py
