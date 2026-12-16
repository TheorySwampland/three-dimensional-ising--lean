module

public import UniqueCFT.Lattice.Report.Arc.Separation.Large
public import UniqueCFT.Lattice.Report.Arc.Separation.Small

/-! Uniform decay of finite-volume connected pairs, including
boxes that cut directly through the second mark. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {j : ι → ℕ} {v : ι → Site}

theorem small_box (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hj : ∀ i, j i ≤ 2*delay h * (latticeRadius (v i)+1))
    (J V : Local A Y) (x e : ι → Site → Y) :
    (spatial.pull v).Value
      (fun i => connected w a q T (j i) (x i) (e i) J (shiftA A Y (v i) V)) := by
  let s := spatial.pull v
  let l := fun i => width n (delay h) (latticeRadius (v i))
  let k := fun i => delay h * (l i+1)
  have hv : Short s (fun i => latticeRadius (v i)) := spatial_short.pull v
  have hs : Short s j := (hv.lower (2*delay h)).mono hj
  have hn : near s l := (spatial_near.pull v).width n _
  have hG := (s.const_rows V).translate hv
  have hF := truncated_rows s a l J
  refine connected_of_trim w a q T hs x e (trim_error a hn J)
    (far_trim a hn hv V) hF hG ?_
  refine small_local (k := k) (l := l) h hc ho (hn.lower (delay_pos h)) hs (fun _ => le_rfl)
    (fun i => truncate_reads a (l i) J) ?_ hF
    (shield_rows ((truncated_rows s a l V).translate hv) l) x e
  intro i
  exact shield_outside (truncate_reads a (l i) V) 0 (v i) (by rw [sub_zero])

theorem all_boxes (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (j : ι → ℕ) (v : ι → Site) (J V : Local A Y) (x e : ι → Site → Y) :
    (spatial.pull v).Value
      (fun i => connected w a q T (j i) (x i) (e i) J (shiftA A Y (v i) V)) := by
  let P := fun i => 2*delay h * (latticeRadius (v i)+1) ≤ j i
  refine Scale.Value.split P ?_ ?_
  · have hu := large_box (ι := Subtype P) h hc ho
      (j := fun i => j i.val) (v := fun i => v i.val)
      (fun i => i.property) J V (fun i => x i.val) (fun i => e i.val)
    exact hu
  have hu := small_box (ι := {i // ¬P i}) h hc ho
    (j := fun i => j i.val) (v := fun i => v i.val)
    (fun i => le_of_not_ge i.property) J V (fun i => x i.val) (fun i => e i.val)
  exact hu

theorem finite_pair (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (J V : Local A Y) (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) :
    (spatial.pull Prod.snd).Bound (fun z : ℕ × Site =>
      l (connected w a q T z.1 x e J (shiftA A Y z.2 V))) :=
  all_boxes h hc ho Prod.fst Prod.snd J V (fun _ => x) (fun _ => e) l

end UniqueCFT.Report.Arc.Separation
end
