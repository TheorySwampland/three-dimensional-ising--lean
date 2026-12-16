module

public import UniqueCFT.Lattice.Report.Arc.Separation.Local
public import UniqueCFT.Lattice.Report.Arc.Separation.Radius
public import UniqueCFT.Lattice.Report.Arc.ShiftRule

/-! The first factor can be any fixed localized reading. The second
can be an entire family, provided a finite approximation stays outside
the inner box and inside a box of polynomial diameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {l m : ι → ℕ}
    {G U : ι → A ⊗[ℝ] ↥(localized Y)} {u : ι → Site}

omit [Fintype Y] [FiniteDimensional ℝ A] in
theorem residual_split (R : Module.End A (A ⊗[ℝ] ↥(localized Y))) (n : ℕ) (u : Site)
    (f g f' g' : A ⊗[ℝ] ↥(localized Y)) :
    residual R n u f g = residual R n u f' g' +
      residual R n u (f-f') g + residual R n u f' (g-g') := by
  simp only [residual,map_sub,LinearMap.sub_apply]
  abel

theorem compare (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hs : near s l) (hl : Short s l) (hm : Short s m)
    (hu : Short s (fun i => latticeRadius (u i)))
    (hh : ∀ i, latticeRadius (n • u i) + l i ≤ m i)
    (hx : ∀ i, ReadsBox (m i) (U i))
    (ht : ∀ i, Outside (n • u i) (size n (delay h * (l i + 1))) (U i))
    (hG : s.coarse.Rows G) (hU : s.Rows (fun i => G i - U i))
    (f : A ⊗[ℝ] ↥(localized Y)) :
    s.Rows (fun i => residual (reverse w a q T) n (u i) f (G i)) := by
  let k := fun i => delay h * (l i+1)
  let j := fun i => delay h * (m i+1) + (k i + latticeRadius (u i))
  have hj : Short s j := (hm.lower (delay h)).add ((hl.lower (delay h)).add hu)
  have hU' : s.coarse.Rows U := (hG.sub hU.slow).congr fun _ => sub_sub_cancel _ _
  let H := fun i => truncate a (l i) f
  have hH : s.coarse.Rows H := truncated_rows s a l f
  have h₁ := local_residual (s := s) (j := j) (k := k) (l := l) (m := m)
    (F := H) (G := U) (u := u) h (massGrowth w a q T) hc ho (hs.lower (delay_pos h)) hj.succ
    (fun _ => le_rfl) (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_left _ _)
    (fun i => truncate_reads a (l i) f)
    (fun i => (truncate_reads a (l i) f).translate _ (hh i)) hx ht hH hU'
    (hH.translate (hu.scale n)) ((hH.map h.continuous).translate hu)
  have hE := trim_error a hs f
  have h₂ := (((hE.translate (hu.scale n)).prod hG).map h.continuous).sub
    (((hE.map h.continuous).translate hu).prod (hG.map h.continuous))
  have h₃ := ((hU.left (hH.translate (hu.scale n))).map h.continuous).sub
    ((hU.map h.continuous).left ((hH.map h.continuous).translate hu))
  exact ((h₁.add h₂).add h₃).congr fun i =>
    (residual_split (reverse w a q T) n (u i) f (G i) (H i) (U i)).symm

end UniqueCFT.Report.Arc.Separation
end
