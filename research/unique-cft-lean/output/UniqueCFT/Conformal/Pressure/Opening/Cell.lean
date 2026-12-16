module

public import UniqueCFT.Conformal.Pressure.Opening.Cover
public import UniqueCFT.Conformal.Pressure.Budget.Test
public import UniqueCFT.Conformal.Pressure.Thin

/-!
# Transport of the two negative openings

All separation and matrix tests are in a common inertial frame. The
modular conjugation takes its lower half to the positive windows of
the thin-opening estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Opening

open Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G)
    (hl : Sweep.PlanarLocal (planeNet G.net)) {I J : Set ℝ} {r D : ℝ}

theorem cell_eq (hr : 0 < r) (hi : IsOpen I) (D : ℝ) :
    cell G.net hr I D =
      conjugate (motion K hr).u (planeNet G.net (sheet I (r*D))) :=
  ((motion K hr).window (sheet_open hi _)).symm

include K hl in
theorem cell_apart (hr : 0 < r) (hi : IsOpen I) (hj : IsOpen J)
    (hd : Disjoint I J) (D : ℝ) :
    Apart (cell G.net hr I D) (cell G.net hr J D) := by
  rw [cell_eq K hr hi,cell_eq K hr hj]
  exact (hl.locality (A := sheet I (r*D)) (B := sheet J (r*D))
    (disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx.1 hy.1)).conjugate _

include K hl in
theorem base_apart (hr : 0 < r) (hi : IsOpen I) (D : ℝ) :
    Apart (G.net.cut 0) (cell G.net hr I D) := by
  rw [cell_eq K hr hi,show G.net.cut 0 =
    conjugate (motion K hr).u (planeNet G.net (above 0)) from (motion K hr).cut.symm]
  exact (hl.locality (A := above 0) (B := sheet I (r*D))
    (disjoint_left.mpr fun z hz hy =>
    (show 0 < z.im from hz).not_ge hy.2.2.le)).conjugate _

include K hl in
theorem cell_approx [TopologicalSpace.SeparableSpace H] (hr : 0 < r) (hi : IsOpen I) (D : ℝ) :
    Approximable (cell G.net hr I D) := by
  rw [cell_eq K hr hi,planeNet_open _ (sheet_open hi _)]
  obtain ⟨_,hm⟩ := RailTests.approx (compactTests_develop hl (sheet_open hi (r*D)))
  exact ⟨_,hm.conjugate _⟩

def positive (I : Set ℝ) (e : ℝ) : Set ℂ :=
  {z | z.re ∈ I ∧ 0 < z.im ∧ z.im < e}

theorem positive_open (hi : IsOpen I) (e : ℝ) : IsOpen (positive I e) :=
  (hi.preimage Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem reflect_develop {p : Point} {e : ℝ} (hp : p ∈ develop (sheet I e)) :
    reflect p ∈ develop (positive I e) := by
  intro z hz
  let y : ℂ := ⟨z.re,-z.im⟩
  have hy : y ∈ shadow p := by
    rw [mem_shadow,← reflect_spacelike,show reflect (plane y) = plane z by simp [plane,y,reflect]]
    exact mem_shadow.mp hz
  obtain ⟨hx,h₁,h₂⟩ := hp hy
  exact ⟨hx,neg_neg_iff_pos.mp h₂,neg_lt_neg_iff.mp h₁⟩

include K in
theorem mirror_cell (hr : 0 < r) (hi : IsOpen I) (hij : I ⊆ J) (D : ℝ) :
    InTilt G.net hr D J ((mirror G.base).image (cell G.net hr I D)) := by
  refine ⟨positive I (r*D),positive_open hi _,?_,fun _ hz => ⟨hij hz.1,hz.2⟩⟩
  rw [cell, chartNet,K.mirror_image _ ((tilt hr 0).isOpenMap _
    (isOpen_develop (sheet_open hi _)))]
  apply G.net.mono
  intro p hp
  obtain ⟨q,hq,he⟩ := hp
  refine ⟨reflect q,reflect_develop hq,?_⟩
  rw [show tilt hr 0 (reflect q) = reflect (tilt hr 0 q) by
    simp [tilt_apply,reflect,neg_div],he,reflect_twice]

end UniqueCFT.Entropy.Pressure.Opening
end
