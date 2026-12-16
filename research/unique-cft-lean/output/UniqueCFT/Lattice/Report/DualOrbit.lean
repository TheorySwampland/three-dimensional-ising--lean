module

public import UniqueCFT.Lattice.Report.Settles
public import UniqueCFT.Lattice.Report.Response.Orbit

/-! Two calibrated geometric orbits from a common initial channel.
Their block ratios can be chosen arbitrarily large. Settling of their
conditional probabilities suffices for full uniqueness of all magnetic
scaling limits. No such settling is assumed in the construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

/-- One common instrument, calibration box multiplier and anchor, with
two different incommensurable block ratios. -/
structure DualOrbit (ν : CriticalState) where
  p : NormalizationTest
  r : ℝ
  inside : r < 1/2
  support : tsupport ⇑p.test ⊆ Metric.closedBall 0 r
  P : Protocol ν p
  s : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  first : 1 < n
  second : 1 < m
  irrational : Irrational (Real.log n / Real.log m)
  anchor : P.menu.A
  left : Orbit P s n
  right : Orbit P s m
  common : left.state 0 = right.state 0
  certifyLeft : P.Certified d n
  certifyRight : P.Certified d m
  updateLeft : left.Automatic d anchor
  updateRight : right.Automatic d anchor

theorem exists_dualOrbit (ν : CriticalState) (N : ℕ) :
    ∃ O : DualOrbit ν, N ≤ O.s ∧ N ≤ O.n ∧ N ≤ O.m := by
  obtain ⟨p, r, hr, hp⟩ := exists_interior_test
  obtain ⟨P⟩ := exists_protocol ν p
  obtain ⟨d, _, h⟩ := P.eventually_certified hr hp
  obtain ⟨M, hm⟩ := eventually_atTop.mp h
  obtain ⟨n, m, hN, hM, hn, hm', hlog⟩ := exists_large_incommensurable (max N M)
  obtain ⟨C⟩ := hm n ((le_max_right _ _).trans hN)
  obtain ⟨D⟩ := hm m ((le_max_right _ _).trans hM)
  obtain ⟨s, hs, i, hi⟩ := ((eventually_ge_atTop N).and P.late).exists
  let W := Allowed.initial hi
  obtain ⟨a⟩ := ((W.copies 0).kernel (fun _ => false)).nonempty
  obtain ⟨O, ho, hl⟩ := C.run W a
  obtain ⟨V, hv, hr'⟩ := D.run W a
  exact ⟨⟨p, r, hr, hp, P, s, d, n, m, hn, hm', hlog, a, O, V, ho.trans hv.symm,
    C, D, hl, hr'⟩, hs, (le_max_left _ _).trans hN, (le_max_left _ _).trans hM⟩

namespace DualOrbit

variable {ν : CriticalState} (O : DualOrbit ν)

/-- It suffices to test a countable collection of finite modifications
of the single agreed exterior. -/
def Settles : Prop :=
  O.left.SettlesOn (fun _ => O.anchor) ∧ O.right.SettlesOn (fun _ => O.anchor)

theorem full (h : O.Settles) : UniqueFullLimit ν :=
  h.1.converges.full h.2.converges O.first O.second O.irrational
    O.inside O.support O.inside O.support

theorem full_of_pointwise (hl : O.left.Settles) (hr : O.right.Settles) : UniqueFullLimit ν :=
  O.full ⟨hl.on_table _, hr.on_table _⟩

end DualOrbit

theorem unique_of_settling (ν : CriticalState) (h : ∀ O : DualOrbit ν, O.Settles) :
    UniqueFullLimit ν := by
  obtain ⟨O, _⟩ := exists_dualOrbit ν 0
  exact O.full (h O)

end UniqueCFT.Report
end
