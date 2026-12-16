module

public import UniqueCFT.Lattice.Report.Arc.Separation.Average
public import UniqueCFT.Lattice.Report.Arc.Separation.Cases

/-! For posterior boxes too small to contain the two supports with
a margin, either the second reading is exterior and constant, or
one can still resample around the first mark. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}
    {F G : ι → Local A Y} {j k l : ι → ℕ} {v : ι → Site}

omit [Fintype Y] in
theorem at_origin (x : Site → Y) : Projection.shift 0 x = x :=
  funext fun i => congrArg x (zero_add i)

omit [Fintype Y] in
theorem origin_outside {r : ℕ} {g : Local A Y} (he : Outside 0 r g)
    (x y : Site → Y) (hxy : ∀ i, i ∉ box r → x i = y i) : eval x g = eval y g := by
  simpa only [neg_zero,at_origin] using he x y hxy

theorem outside_zero {m r : ℕ} (hj : m ≤ r) (x e : Site → Y)
    (f g : Local A Y) (he : Outside 0 (size n r) g) :
    connected w a q T m x e f g = 0 := by
  have h' : ∀ y z, (∀ i, i ∉ box (size n m) → y i = z i) → eval y g = eval z g := by
    intro y z hyz
    exact origin_outside he y z fun i hi => hyz _ fun hu => hi
      (mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hu).trans
        (panel_width n hj)))
  have hg := expect_mul_outer w a q T x e (fun _ => 1) (fun y => eval y g) h'
  simp only [one_mul,expect,mul_one,mass_total] at hg
  rw [connected,expect_mul_outer w a q T _ _ _ _ h',show expect w a q T m x e
    (fun y => eval y g) = eval e g from hg,sub_self]

variable [FiniteDimensional ℝ A]

theorem inner_connected (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) {m r : ℕ} (hj : r ≤ m) (x e : Site → Y)
    (f g : Local A Y) (he : Outside 0 (size n r) g) :
    connected w a q T m x e f g =
      expect w a q T m x e (fun y => discrepancy w a q T r x y f * eval y g) -
        discrepancy w a q T m x e f * observed w a q T m x e g := by
  have ht := expect_exterior w a q T hc.compatible ho hj x e
    (fun y => eval y f) (fun y => eval y g) (origin_outside he)
  have h₁ : expect w a q T m x e (fun y => discrepancy w a q T r x y f * eval y g) =
      expect w a q T m x e (fun y => eval y f * eval y g) -
        eval x (reverse w a q T f) * observed w a q T m x e g := by
    rw [ht,observed_apply,←expect_mul]
    simp only [discrepancy,sub_mul,expect,mul_sub,Finset.sum_sub_distrib]
  rw [h₁,connected,discrepancy,observed_apply]
  ring

set_option maxHeartbeats 400000 in
theorem medium (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hs : near s k) (hj : Short s j)
    (hk : ∀ i, delay h * (l i+1) ≤ k i) (hm : ∀ i, k i ≤ j i)
    (hf : ∀ i, ReadsBox (l i) (F i)) (he : ∀ i, Outside 0 (size n (k i)) (G i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G) (x e : ι → Site → Y) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i)) := by
  have ht := inner_error h (massGrowth w a q T) hs hj.succ hk hf hF hG (fun _ => 0) x e
  simp only [at_origin,smul_zero] at ht
  have hu := (finite_error h (fun i => (hk i).trans (hm i)) (hs.mono hm) x e hf hF).mul
    (observed_bound w a q T (s := s.coarse) hj x e hG)
  exact (ht.sub hu).congr fun i => (inner_connected hc ho (hm i) _ _ _ _ (he i)).symm

theorem small_local (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (hs : near s k) (hj : Short s j)
    (hk : ∀ i, delay h * (l i+1) ≤ k i)
    (hf : ∀ i, ReadsBox (l i) (F i)) (he : ∀ i, Outside 0 (size n (k i)) (G i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G) (x e : ι → Site → Y) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i)) := by
  refine Scale.Value.split (fun i => k i ≤ j i) ?_ ?_
  · let π : {i // k i ≤ j i} → ι := Subtype.val
    exact medium h hc ho (hs.pull π) (hj.pull π) (fun i => hk (π i)) (fun i => i.property)
      (fun i => hf (π i)) (fun i => he (π i)) (hF.pull π) (hG.pull π)
      (fun i => x (π i)) (fun i => e (π i))
  intro b
  refine (Scale.zero _).congr fun i => ?_
  change 0 = b (connected w a q T (j i) (x i) (e i) (F i) (G i))
  rw [outside_zero (le_of_not_ge i.property) _ _ _ _ (he i.val),map_zero]

end UniqueCFT.Report.Arc.Separation
end
