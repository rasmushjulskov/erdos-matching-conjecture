#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
export LEAN_MEM_MB=4000
for upstream in Basic SpectralCore MomentsCount SwapAvg SpectralK CertificateDefs \
    SpectralRatio SpectralMixed MomentsProj SpectralResidual SpectralProj MomentsCompare
do
    nice -n 15 ./scripts/lean.sh check "src/EMC/$upstream.lean"
    nice -n 15 ./scripts/lean.sh replay "EMC.$upstream"
done
for mod in Definitions TwinShift TwinSections GraphChord TwinColex TwinChord \
    TwinTower TwinEndBridge SliceStars K3Shift K3Chord LS3HallDual Selector ChordInduction \
    ChordCut ChordMass ChordInterior ChordStep LastShift SelectorBound \
    SelectorCount SelectorAverage ChordEquality KneserStep ShiftOrientation \
    ReverseStar ReverseClique ShiftRigidity EqualitySections EqualityTower \
    EqualityTransfer GraphRigidity ThreePatterns ThreeBlock ThreeRigidity \
    ChordBand ChordNested ChordProjection ChordMatrix ChordJoint \
    ChordWeights ChordBoundary ChordRows ChordDensity ChordUpper \
    ChordSplit ChordShare ChordOutside ChordExtend ChordCoupling ChordTransport \
    ChordTransfer ChordContraction ChordFlux ChordFirstIdentity \
    ChordLine ChordLocal ChordObstruction ChordConclusion \
    CertGram CertEnvelope CertResidual CertConvolution CertConclusion \
    CertStrip CertMesh CertLow CertHigh CertMiddle CertFar CertSmall CertMedium \
    CertLarge CertAtlas CertRegions \
    ChordEquations ChordRange ChordVariance ChordEnergy ChordRates \
    ChordSpectral ChordMix ChordMixTotal ChordSandwich ChordClique CertWindow \
    WeightProduct WeightThird WeightSum WeightPower WeightLimit WeightApprox \
    WeightRatio WeightGap WeightSharp WeightFour CliqueScalar CliqueGap
do
    nice -n 15 ./scripts/lean.sh check "src/Erdos1020General/$mod.lean"
done
for mod in Definitions TwinShift TwinSections GraphChord TwinColex TwinChord \
    TwinTower TwinEndBridge SliceStars K3Shift K3Chord LS3HallDual Selector ChordInduction \
    ChordCut ChordMass ChordInterior ChordStep LastShift SelectorBound \
    SelectorCount SelectorAverage ChordEquality KneserStep ShiftOrientation \
    ReverseStar ReverseClique ShiftRigidity EqualitySections EqualityTower \
    EqualityTransfer GraphRigidity ThreePatterns ThreeBlock ThreeRigidity \
    ChordBand ChordNested ChordProjection ChordMatrix ChordJoint \
    ChordWeights ChordBoundary ChordRows ChordDensity ChordUpper \
    ChordSplit ChordShare ChordOutside ChordExtend ChordCoupling ChordTransport \
    ChordTransfer ChordContraction ChordFlux ChordFirstIdentity \
    ChordLine ChordLocal ChordObstruction ChordConclusion \
    CertGram CertEnvelope CertResidual CertConvolution CertConclusion \
    CertStrip CertMesh CertLow CertHigh CertMiddle CertFar CertSmall CertMedium \
    CertLarge CertAtlas CertRegions \
    ChordEquations ChordRange ChordVariance ChordEnergy ChordRates \
    ChordSpectral ChordMix ChordMixTotal ChordSandwich ChordClique CertWindow \
    WeightProduct WeightThird WeightSum WeightPower WeightLimit WeightApprox \
    WeightRatio WeightGap WeightSharp WeightFour CliqueScalar CliqueGap
do
    nice -n 15 ./scripts/lean.sh replay "Erdos1020General.$mod"
done
echo 'PASS graph base, averaged selector, trimming, rigidity, spectral inequalities and equality transfer'
