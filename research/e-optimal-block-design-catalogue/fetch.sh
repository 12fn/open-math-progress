set -eu
base=https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/database
for g in v10-q6-x0 v12-q2-x0 v13-q4-x4 v14-q3-x1 v14-q5-x7; do
 f=$g.ga.txt.bz2
 curl -fsSL --retry 2 "$base/v-q-graph/$f" -o "source/$f"
done
for d in v10-q6-k5-b12-ext1.igm v10-q6-k5-b30-ext1.ig v12-q2-k5-b120-ext1.igm v13-q4-k5-b65-ext1.igm v14-q3-k5-b84-ext1.igm v14-q3-k6-b56-ext1.igm v14-q3-k7-b40-ext1.igm v14-q5-k6-b63-ext1.igm v14-q5-k7-b58-ext1.igm; do
 f=$d.txt.bz2
 curl -fsSL --retry 2 "$base/v-q-k-b-ext/$f" -o "source/$f"
done
(cd source && sha256sum -c SHA256SUMS)
