set -eu
vf="$HOME/.cache/erdos-1020-general/v3full"
python3 -B -S "$X/test_full.py"
python3 -B -S "$X/bind.py" "$K" --manifest "$B/rebuild/final/expected.closure" --meta "$vf/repo/meta/full"
sample=$(find "$vf/objects/full-core-1" -name 'Basic.olean' -path '*/lib/EMC/Basic.olean' | head -1)
if test -n "$sample"; then
  python3 -B -S -u "$X/check_reader.py" "$K" --sample "${sample%/EMC/Basic.olean}" --modules EMC.Basic EMC.CertificateDefs Erdos1020General.DyadCore Erdos1020General.Definitions Erdos1020General.CertStrip Erdos1020General.DyadOps
else
  python3 -B -S -u "$X/check_reader.py" "$K"
fi
