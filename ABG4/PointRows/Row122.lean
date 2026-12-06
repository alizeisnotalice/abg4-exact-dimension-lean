module

public import ABG4.PointRows.Check122G0
public import ABG4.PointRows.Check122G1
public import ABG4.PointRows.Check122G2
public import ABG4.PointRows.Check122G3

@[expose] public section
namespace ABG4.R42PointRows.Row122

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem points : ∀ s ∈ samples, FastPoint s := by
  intro s hs
  obtain ⟨c,hc,hs⟩ := List.mem_flatten.mp hs
  simp only [chunks,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point0 _ hs
  · exact point1 _ hs
  · exact point2 _ hs
  · exact point3 _ hs
  · exact point4 _ hs
  · exact point5 _ hs
  · exact point6 _ hs
  · exact point7 _ hs
  · exact point8 _ hs
  · exact point9 _ hs
  · exact point10 _ hs
  · exact point11 _ hs
  · exact point12 _ hs
  · exact point13 _ hs
  · exact point14 _ hs
  · exact point15 _ hs
  · exact point16 _ hs
  · exact point17 _ hs
  · exact point18 _ hs
  · exact point19 _ hs
  · exact point20 _ hs
  · exact point21 _ hs
  · exact point22 _ hs
  · exact point23 _ hs
  · exact point24 _ hs
  · exact point25 _ hs
  · exact point26 _ hs
  · exact point27 _ hs
  · exact point28 _ hs
  · exact point29 _ hs
  · exact point30 _ hs
  · exact point31 _ hs

private theorem inputs : ∀ s ∈ samples, ABG4.FixedR42Row.DataGuard s.input := by
  intro s hs
  obtain ⟨c,hc,hs⟩ := List.mem_flatten.mp hs
  simp only [chunks,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact data0 _ hs
  · exact data1 _ hs
  · exact data2 _ hs
  · exact data3 _ hs
  · exact data4 _ hs
  · exact data5 _ hs
  · exact data6 _ hs
  · exact data7 _ hs
  · exact data8 _ hs
  · exact data9 _ hs
  · exact data10 _ hs
  · exact data11 _ hs
  · exact data12 _ hs
  · exact data13 _ hs
  · exact data14 _ hs
  · exact data15 _ hs
  · exact data16 _ hs
  · exact data17 _ hs
  · exact data18 _ hs
  · exact data19 _ hs
  · exact data20 _ hs
  · exact data21 _ hs
  · exact data22 _ hs
  · exact data23 _ hs
  · exact data24 _ hs
  · exact data25 _ hs
  · exact data26 _ hs
  · exact data27 _ hs
  · exact data28 _ hs
  · exact data29 _ hs
  · exact data30 _ hs
  · exact data31 _ hs

theorem checked : CheckedRow 122 samples total :=
  ⟨by decide +kernel, points, inputs, by decide +kernel⟩

end ABG4.R42PointRows.Row122
