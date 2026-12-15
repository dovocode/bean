#!/usr/bin/env bash
# Called only on a fresh tree assembled from verified Git blobs.
set -euo pipefail
bean=$(realpath "${CARGO_TARGET_DIR:-target}/debug/bean")
theory=$(realpath examples/propositional.bean)
cp tests/reference/projects/{Packing.v,route.p} "$1"
cd "$1"
(cd tlapm/zenon && sh configure && make byt)
zenon=(ocamlrun tlapm/zenon/zenon.byt -itptp -ol)
"${zenon[@]}" route.p >proof
grep -F 'PROOF-FOUND' proof
"$bean" verdict "$theory" --offline
sed '/by_cash/d' route.p >broken.p
sed '/given by_cash:/d' "$theory" >broken.bean
if "${zenon[@]}" broken.p >log 2>&1; then exit 1; fi
grep -F 'NO-PROOF' log
if "$bean" verdict broken.bean --offline >log 2>&1; then exit 1; fi
grep -F 'either_route' log

make -C hierarchy-builder -j4
mkdir libraries
ln -s "$PWD/hierarchy-builder/HB" libraries/HB
export ROCQPATH="$PWD/libraries${ROCQPATH:+:$ROCQPATH}"
make -C math-comp -j4
make -C math-comp -j4 test-suite ROCQLIBS="-R . mathcomp"
rocq compile -Q hierarchy-builder/HB HB -R math-comp mathcomp Packing.v >report
grep -Fx 'Closed under the global context' report
sed 's/x == x/x == [::]/' Packing.v >Invalid.v
if rocq compile -Q hierarchy-builder/HB HB -R math-comp mathcomp Invalid.v >log 2>&1; then exit 1; fi
grep -iE 'unify|refine|elpi|type|proof' log
