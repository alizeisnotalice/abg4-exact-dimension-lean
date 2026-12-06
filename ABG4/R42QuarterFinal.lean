module

public import ABG4.R42QuarterPhysicalEndpoint
public import ABG4.QuarterParentLedger.Guards
public import ABG4.R42SlopeVerifiedAtlas
public import ABG4.R42QuarterFinal.Midpoint000
public import ABG4.R42QuarterFinal.Midpoint008
public import ABG4.R42QuarterFinal.Midpoint016
public import ABG4.R42QuarterFinal.Midpoint024
public import ABG4.R42QuarterFinal.Midpoint032
public import ABG4.R42QuarterFinal.Midpoint040
public import ABG4.R42QuarterFinal.Midpoint048
public import ABG4.R42QuarterFinal.Midpoint056
public import ABG4.R42QuarterFinal.Midpoint064
public import ABG4.R42QuarterFinal.Midpoint072
public import ABG4.R42QuarterFinal.Midpoint080
public import ABG4.R42QuarterFinal.Midpoint088
public import ABG4.R42QuarterFinal.Midpoint096
public import ABG4.R42QuarterFinal.Midpoint104
public import ABG4.R42QuarterFinal.Midpoint112
public import ABG4.R42QuarterFinal.Midpoint120
public import ABG4.R42QuarterFinal.Slope000
public import ABG4.R42QuarterFinal.Slope008
public import ABG4.R42QuarterFinal.Slope016
public import ABG4.R42QuarterFinal.Slope024
public import ABG4.R42QuarterFinal.Slope032
public import ABG4.R42QuarterFinal.Slope040
public import ABG4.R42QuarterFinal.Slope048
public import ABG4.R42QuarterFinal.Slope056
public import ABG4.R42QuarterFinal.Slope064
public import ABG4.R42QuarterFinal.Slope072
public import ABG4.R42QuarterFinal.Slope080
public import ABG4.R42QuarterFinal.Slope088
public import ABG4.R42QuarterFinal.Slope096
public import ABG4.R42QuarterFinal.Slope104
public import ABG4.R42QuarterFinal.Slope112
public import ABG4.R42QuarterFinal.Slope120
public import ABG4.R42QuarterFinal.Slope128
public import ABG4.R42QuarterFinal.Slope136
public import ABG4.R42QuarterFinal.Slope144
public import ABG4.R42QuarterFinal.Slope152
public import ABG4.R42QuarterFinal.Slope160
public import ABG4.R42QuarterFinal.Slope168
public import ABG4.R42QuarterFinal.Slope176
public import ABG4.R42QuarterFinal.Slope184
public import ABG4.R42QuarterFinal.Slope192
public import ABG4.R42QuarterFinal.Slope200
public import ABG4.R42QuarterFinal.Slope208
public import ABG4.R42QuarterFinal.Slope216
public import ABG4.R42QuarterFinal.Slope224
public import ABG4.R42QuarterFinal.Slope232
public import ABG4.R42QuarterFinal.Slope240
public import ABG4.R42QuarterFinal.Slope248
public import ABG4.R42QuarterFinal.Slope256
public import ABG4.R42QuarterFinal.Slope264
public import ABG4.R42QuarterFinal.Slope272
public import ABG4.R42QuarterFinal.Slope280
public import ABG4.R42QuarterFinal.Slope288
public import ABG4.R42QuarterFinal.Slope296
public import ABG4.R42QuarterFinal.Slope304
public import ABG4.R42QuarterFinal.Slope312
public import ABG4.R42QuarterFinal.Slope320
public import ABG4.R42QuarterFinal.Slope328
public import ABG4.R42QuarterFinal.Slope336
public import ABG4.R42QuarterFinal.Slope344
public import ABG4.R42QuarterFinal.Slope352
public import ABG4.R42QuarterFinal.Slope360
public import ABG4.R42QuarterFinal.Slope368
public import ABG4.R42QuarterFinal.Slope376
public import ABG4.R42QuarterFinal.Slope384
public import ABG4.R42QuarterFinal.Slope392
public import ABG4.R42QuarterFinal.Slope400
public import ABG4.R42QuarterFinal.Slope408
public import ABG4.R42QuarterFinal.Slope416
public import ABG4.R42QuarterFinal.Slope424
public import ABG4.R42QuarterFinal.Slope432
public import ABG4.R42QuarterFinal.Slope440
public import ABG4.R42QuarterFinal.Slope448
public import ABG4.R42QuarterFinal.Slope456
public import ABG4.R42QuarterFinal.Slope464
public import ABG4.R42QuarterFinal.Slope472
public import ABG4.R42QuarterFinal.Slope480
public import ABG4.R42QuarterFinal.Slope488
public import ABG4.R42QuarterFinal.Slope496
public import ABG4.R42QuarterFinal.Slope504

@[expose] public section
namespace ABG4.R42QuarterFinal

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Filter Harmonic MeasureTheory Set
open scoped ENNReal Topology
open ABG4.MixedSignedEndpoint ABG4.PhysicalMixedLayout ABG4.R42QuarterPhysicalEndpoint

noncomputable abbrev P := ABG4.QuarterParentLedger.parentGuards
noncomputable abbrev L := ABG4.R42SlopeVerifiedAtlas.ledger

private theorem midpointBlocks (b j : ℕ) (hb : b < 16) (hj : j < 8) :
    midpointAttachedRow P.candidate (b*8+j) = true := by
  interval_cases b
  · exact Midpoint000.checked j hj
  · exact Midpoint008.checked j hj
  · exact Midpoint016.checked j hj
  · exact Midpoint024.checked j hj
  · exact Midpoint032.checked j hj
  · exact Midpoint040.checked j hj
  · exact Midpoint048.checked j hj
  · exact Midpoint056.checked j hj
  · exact Midpoint064.checked j hj
  · exact Midpoint072.checked j hj
  · exact Midpoint080.checked j hj
  · exact Midpoint088.checked j hj
  · exact Midpoint096.checked j hj
  · exact Midpoint104.checked j hj
  · exact Midpoint112.checked j hj
  · exact Midpoint120.checked j hj

theorem midpointRows (i : ℕ) (hi : i < 128) : midpointAttachedRow P.candidate i = true := by
  have h := midpointBlocks (i/8) (i%8) (by omega) (Nat.mod_lt _ (by decide))
  rwa [show i/8*8+i%8 = i by omega] at h

private theorem slopeBlocks (b j : ℕ) (hb : b < 64) (hj : j < 8) :
    slopeAttachedRow P.candidate L (b*8+j) = true := by
  interval_cases b
  · exact Slope000.checked j hj
  · exact Slope008.checked j hj
  · exact Slope016.checked j hj
  · exact Slope024.checked j hj
  · exact Slope032.checked j hj
  · exact Slope040.checked j hj
  · exact Slope048.checked j hj
  · exact Slope056.checked j hj
  · exact Slope064.checked j hj
  · exact Slope072.checked j hj
  · exact Slope080.checked j hj
  · exact Slope088.checked j hj
  · exact Slope096.checked j hj
  · exact Slope104.checked j hj
  · exact Slope112.checked j hj
  · exact Slope120.checked j hj
  · exact Slope128.checked j hj
  · exact Slope136.checked j hj
  · exact Slope144.checked j hj
  · exact Slope152.checked j hj
  · exact Slope160.checked j hj
  · exact Slope168.checked j hj
  · exact Slope176.checked j hj
  · exact Slope184.checked j hj
  · exact Slope192.checked j hj
  · exact Slope200.checked j hj
  · exact Slope208.checked j hj
  · exact Slope216.checked j hj
  · exact Slope224.checked j hj
  · exact Slope232.checked j hj
  · exact Slope240.checked j hj
  · exact Slope248.checked j hj
  · exact Slope256.checked j hj
  · exact Slope264.checked j hj
  · exact Slope272.checked j hj
  · exact Slope280.checked j hj
  · exact Slope288.checked j hj
  · exact Slope296.checked j hj
  · exact Slope304.checked j hj
  · exact Slope312.checked j hj
  · exact Slope320.checked j hj
  · exact Slope328.checked j hj
  · exact Slope336.checked j hj
  · exact Slope344.checked j hj
  · exact Slope352.checked j hj
  · exact Slope360.checked j hj
  · exact Slope368.checked j hj
  · exact Slope376.checked j hj
  · exact Slope384.checked j hj
  · exact Slope392.checked j hj
  · exact Slope400.checked j hj
  · exact Slope408.checked j hj
  · exact Slope416.checked j hj
  · exact Slope424.checked j hj
  · exact Slope432.checked j hj
  · exact Slope440.checked j hj
  · exact Slope448.checked j hj
  · exact Slope456.checked j hj
  · exact Slope464.checked j hj
  · exact Slope472.checked j hj
  · exact Slope480.checked j hj
  · exact Slope488.checked j hj
  · exact Slope496.checked j hj
  · exact Slope504.checked j hj

theorem slopeRows (i : ℕ) (hi : i < 512) : slopeAttachedRow P.candidate L i = true := by
  have h := slopeBlocks (i/8) (i%8) (by omega) (Nat.mod_lt _ (by decide))
  rwa [show i/8*8+i%8 = i by omega] at h

theorem numerical : NumericalGuards P L :=
  ⟨ABG4.QuarterParentLedger.vertical, ABG4.QuarterParentLedger.fourthBudget, midpointRows, slopeRows⟩

theorem generator_and_high_sites :
    ∃ (t : Ambient 2 → ℝ) (B : GeneratorBounds t), Nonempty (HighSiteEstimates B) :=
  ABG4.R42QuarterPhysicalEndpoint.generator_and_high_sites P L numerical

theorem exact_dimension :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) :=
  ABG4.R42QuarterPhysicalEndpoint.exact_dimension P L numerical

#print axioms midpointRows
#print axioms slopeRows
#print axioms numerical
#print axioms generator_and_high_sites
#print axioms exact_dimension

end ABG4.R42QuarterFinal
