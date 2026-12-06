module
public import ABG4.R42SlopeVerifiedRows.Block000
public import ABG4.R42SlopeVerifiedRows.Block008
public import ABG4.R42SlopeVerifiedRows.Block016
public import ABG4.R42SlopeVerifiedRows.Block024
public import ABG4.R42SlopeVerifiedRows.Block032
public import ABG4.R42SlopeVerifiedRows.Block040
public import ABG4.R42SlopeVerifiedRows.Block048
public import ABG4.R42SlopeVerifiedRows.Block056
public import ABG4.R42SlopeVerifiedRows.Block064
public import ABG4.R42SlopeVerifiedRows.Block072
public import ABG4.R42SlopeVerifiedRows.Block080
public import ABG4.R42SlopeVerifiedRows.Block088
public import ABG4.R42SlopeVerifiedRows.Block096
public import ABG4.R42SlopeVerifiedRows.Block104
public import ABG4.R42SlopeVerifiedRows.Block112
public import ABG4.R42SlopeVerifiedRows.Block120
public import ABG4.R42SlopeVerifiedRows.Block128
public import ABG4.R42SlopeVerifiedRows.Block136
public import ABG4.R42SlopeVerifiedRows.Block144
public import ABG4.R42SlopeVerifiedRows.Block152
public import ABG4.R42SlopeVerifiedRows.Block160
public import ABG4.R42SlopeVerifiedRows.Block168
public import ABG4.R42SlopeVerifiedRows.Block176
public import ABG4.R42SlopeVerifiedRows.Block184
public import ABG4.R42SlopeVerifiedRows.Block192
public import ABG4.R42SlopeVerifiedRows.Block200
public import ABG4.R42SlopeVerifiedRows.Block208
public import ABG4.R42SlopeVerifiedRows.Block216
public import ABG4.R42SlopeVerifiedRows.Block224
public import ABG4.R42SlopeVerifiedRows.Block232
public import ABG4.R42SlopeVerifiedRows.Block240
public import ABG4.R42SlopeVerifiedRows.Block248
public import ABG4.R42SlopeVerifiedRows.Block256
public import ABG4.R42SlopeVerifiedRows.Block264
public import ABG4.R42SlopeVerifiedRows.Block272
public import ABG4.R42SlopeVerifiedRows.Block280
public import ABG4.R42SlopeVerifiedRows.Block288
public import ABG4.R42SlopeVerifiedRows.Block296
public import ABG4.R42SlopeVerifiedRows.Block304
public import ABG4.R42SlopeVerifiedRows.Block312
public import ABG4.R42SlopeVerifiedRows.Block320
public import ABG4.R42SlopeVerifiedRows.Block328
public import ABG4.R42SlopeVerifiedRows.Block336
public import ABG4.R42SlopeVerifiedRows.Block344
public import ABG4.R42SlopeVerifiedRows.Block352
public import ABG4.R42SlopeVerifiedRows.Block360
public import ABG4.R42SlopeVerifiedRows.Block368
public import ABG4.R42SlopeVerifiedRows.Block376
public import ABG4.R42SlopeVerifiedRows.Block384
public import ABG4.R42SlopeVerifiedRows.Block392
public import ABG4.R42SlopeVerifiedRows.Block400
public import ABG4.R42SlopeVerifiedRows.Block408
public import ABG4.R42SlopeVerifiedRows.Block416
public import ABG4.R42SlopeVerifiedRows.Block424
public import ABG4.R42SlopeVerifiedRows.Block432
public import ABG4.R42SlopeVerifiedRows.Block440
public import ABG4.R42SlopeVerifiedRows.Block448
public import ABG4.R42SlopeVerifiedRows.Block456
public import ABG4.R42SlopeVerifiedRows.Block464
public import ABG4.R42SlopeVerifiedRows.Block472
public import ABG4.R42SlopeVerifiedRows.Block480
public import ABG4.R42SlopeVerifiedRows.Block488
public import ABG4.R42SlopeVerifiedRows.Block496
public import ABG4.R42SlopeVerifiedRows.Block504

@[expose] public section
namespace ABG4.R42SlopeVerifiedAtlas

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42HybridSlopeLedger

noncomputable abbrev ledger : Ledger := ABG4.R42SlopeVerifiedDirectory.ledger

private theorem checkedBlocks (b j : ℕ) (hb : b < 64) (hj : j < 8) :
    coveredRow ledger (b*8+j) = true := by
  interval_cases b
  · exact ABG4.R42SlopeVerifiedRows.Block000.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block008.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block016.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block024.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block032.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block040.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block048.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block056.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block064.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block072.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block080.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block088.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block096.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block104.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block112.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block120.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block128.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block136.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block144.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block152.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block160.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block168.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block176.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block184.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block192.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block200.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block208.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block216.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block224.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block232.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block240.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block248.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block256.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block264.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block272.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block280.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block288.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block296.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block304.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block312.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block320.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block328.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block336.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block344.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block352.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block360.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block368.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block376.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block384.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block392.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block400.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block408.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block416.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block424.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block432.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block440.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block448.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block456.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block464.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block472.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block480.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block488.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block496.checked j hj
  · exact ABG4.R42SlopeVerifiedRows.Block504.checked j hj

theorem checkedRows (i : ℕ) (hi : i < 512) : coveredRow ledger i = true := by
  have h := checkedBlocks (i/8) (i%8) (by omega) (Nat.mod_lt _ (by decide))
  rwa [show i/8*8+i%8 = i by omega] at h

#print axioms checkedRows

end ABG4.R42SlopeVerifiedAtlas
