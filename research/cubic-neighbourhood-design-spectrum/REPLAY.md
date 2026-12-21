# Reproducing the computation

Use Linux with a systemd user manager, Python 3.10 or later, Bash, GNU C++20 with 128-bit integers, gzip, sed and standard Unix utilities. Assertions must be enabled. The recorded build uses g++ 13.3 on Arm Linux. All paths below are relative to the directory containing this file. No dependency download or external solver is needed.

The [run](run) wrapper applies an 8 GB memory limit and pins jobs to CPUs 5 through 8. On a different machine set the environment variable CPUS to one to four available CPU numbers or a range. Four worker processes share those CPUs. The commands below include the wrapper where needed. Keep input files and binaries separate from any ongoing search.

## Compact archive or complete directory

The portable replay works starting with just the files in the archive, without any precomputed census. Allow roughly a day on one fast core or several hours on four. The script creates a new subdirectory named fresh, stopping if that name already exists. The archive includes the base files required for the controls.

~~~bash
bash from-source.sh
~~~

[The wrapper](from-source.sh) copies the required sources to the new directory, links the base, runs [replay.sh](replay.sh) and checks both interval lists against the regenerated inputs. That script rebuilds the programs, reruns the controls, generates both lists, compares labelled totals, reruns all exact-cover batches with the portable code and checks the new logs. The last line must be `Full replay passed`. On typical systems about 250 MB of space is sufficient.

## Additional modes in the complete directory

These commands require the original census directory as well as index.txt. Each replay mode takes a fresh output directory name. They do not depend on one another.

~~~bash
./run python3 -B certify.py
./run python3 -B replay.py check verify-lists
./run python3 -B replay.py generate regenerate
./run python3 -B replay.py solve cover-replay
./run python3 -B replay.py full full-replay
~~~

* `certify.py` checks every record against the stored inputs. It checks interval boundaries, diagnostics, counts and end of file. It does not search for covers.
* `check` adds the controls, graph predicates, isomorphism checks and orbit sums.
* `generate` repeats both generators, compares every input byte and repeats both independent labelled counts and the controls.
* `solve` reruns all covers on the stored lists as well as the checks in `check`.
* `full` combines regeneration and search, including the comparison with the stored lists.

Only on Arm SVE2 with 128-bit vector length, the optional `--sve` flag to `solve` or `full` chooses the vector implementation on later files. The default replay uses the scalar equivalent. A different compiler, proposal for the initial matrix, or order for tied scores may change node counts. A complete negative replay requires successful exhaustive searches on every representative. Matching a timing, hash or node count alone is insufficient.

The positive controls can also be run using `./run python3 -B positive.py`. In a zip extraction that did not preserve executable permissions, first run `chmod +x run build`. The historical [cross-check](cross.log) replays 200 inputs in each file with a different solver variant. With index.txt and cross.log present, `python3 -B crosscheck.py` compares the ranges, input checksums, verdicts and node counts of those runs. [sources.sha256](sources.sha256) records the main proof sources.

## Archive check

The [portable build check](smoke.log) used an extraction of the compact archive. It compiled the replay programs, regenerated both control lists and reran the high-girth, bipartite and positive order-34 checks. It also replayed one original batch with each of exact, ix and scalar skip. The test used three files from the local census for this last step. The full archive command regenerates those files itself. The proof's complete cover run and separate generation replay are documented in [proof.md](proof.md).

**Published copy.** To keep the repository small, the 226 MB precomputed census is not included here, and the 5,730 per-interval search logs are packed in [logs.tar.xz](logs.tar.xz) (extract with `tar -xJf logs.tar.xz`). The portable route `bash from-source.sh` regenerates the census itself. The census-based replay modes above need a regenerated census.
