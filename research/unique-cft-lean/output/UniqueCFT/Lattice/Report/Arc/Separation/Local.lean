module

public import UniqueCFT.Lattice.Report.Arc.Separation.Mass
public import UniqueCFT.Lattice.Report.Arc.Separation.Tower
public import UniqueCFT.Lattice.Report.Arc.Separation.Upgrade
import Mathlib.Tactic.Positivity

/-! A separated product with both factors still confined to finite
boxes. This step uses a polynomial growth bound only for the outer
posterior. Every approximation in the inner box is uniform in all
exterior letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {j k l m : ι → ℕ}
    {F G : ι → A ⊗[ℝ] ↥(localized Y)} {u : ι → Site}

theorem average_curried (hg : MassGrowth w a q T) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (x e : ι → Site → Y) (Φ : ι → (Site → Y) → A)
    (hΦ : (s.pull Prod.fst).Value (fun z : ι × (Site → Y) => Φ z.1 z.2)) :
    s.Value (fun i => expect w a q T (j i) (x i) (e i) (Φ i)) := by
  let F := fun z : ι × (Site → Y) => Φ z.1 z.2
  have hh (i : ι) : (fun y => F (i,y)) = Φ i := rfl
  have ht := average (s := s) (j := j) (F := F) hg hj x e hΦ
  exact ht.congr fun i => congrArg (expect w a q T (j i) (x i) (e i)) (hh i)

set_option maxHeartbeats 600000 in
theorem inner_error (h : Solved w a q T) (hg : MassGrowth w a q T)
    (hs : near s k) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (hk : ∀ i, delay h * (l i+1) ≤ k i) (hf : ∀ i, ReadsBox (l i) (F i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G)
    (u : ι → Site) (x e : ι → Site → Y) :
    s.Value (fun i => expect w a q T (j i) (x i) (e i) (fun y =>
      discrepancy w a q T (k i) (shift (u i) (x i)) (shift (n • u i) y) (F i) * eval y (G i))) := by
  refine average_curried hg hj x e (fun i y =>
    discrepancy w a q T (k i) (shift (u i) (x i)) (shift (n • u i) y) (F i) * eval y (G i)) ?_
  let v : ι × (Site → Y) → ι := Prod.fst
  have ht := finite_error (s := s.pull v) (j := fun z => k (v z)) (m := fun z => l (v z))
    (F := fun z => F (v z)) h (fun z => hk (v z)) (hs.pull v)
    (fun z => shift (u (v z)) (x (v z))) (fun z => shift (n • u (v z)) z.2)
    (fun z => hf (v z)) (hF.pull v)
  have hG' : (s.pull v).coarse.Rows (fun z => G (v z)) := hG.pull v
  have hu := ht.mul (hG'.value Prod.snd)
  exact hu

omit [Fintype Y] [FiniteDimensional ℝ A] in
theorem ReadsBox.prod {r : ℕ} {f g : A ⊗[ℝ] ↥(localized Y)} (hf : ReadsBox r f)
    (hg : ReadsBox r g) : ReadsBox r (Arc.prod A Y f g) := by
  intro x y he
  rw [eval_prod,eval_prod,hf x y he,hg x y he]

theorem local_residual_value (h : Solved w a q T) (hg : MassGrowth w a q T)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hs : near s k) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (hk : ∀ i, delay h * (l i+1) ≤ k i) (hm : ∀ i, delay h * (m i+1) ≤ j i)
    (hu : ∀ i, k i + latticeRadius (u i) ≤ j i)
    (hf : ∀ i, ReadsBox (l i) (F i))
    (hu' : ∀ i, ReadsBox (m i) (shiftA A Y (n • u i) (F i)))
    (hx : ∀ i, ReadsBox (m i) (G i)) (ht : ∀ i, Outside (n • u i) (size n (k i)) (G i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G)
    (hU : s.coarse.Rows (fun i => shiftA A Y (n • u i) (F i))) (x : ι → Site → Y) :
    s.Value (fun i => eval (x i) (residual (reverse w a q T) n (u i) (F i) (G i))) := by
  let e := fun _ : ι => fun _ : Site => a
  have hs' := hs.mono (show ∀ i, k i ≤ j i from fun i => (Nat.le_add_right _ _).trans (hu i))
  have h₁ := inner_error h hg hs hj hk hf hF hG u x e
  have h₂ := (finite_error h hm hs' x e hx hG).left
    ((hF.map h.continuous).value (fun i => shift (u i) (x i)))
  have h₃ := finite_error h hm hs' x e (fun i => (hu' i).prod (hx i)) (hU.prod hG)
  exact ((h₁.add h₂).sub h₃).congr fun i =>
    (residual_eval hc ho _ (hu i) (x i) (e i) (F i) (G i) (ht i)).symm

theorem local_residual (h : Solved w a q T) (hg : MassGrowth w a q T)
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hs : near s k) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (hk : ∀ i, delay h * (l i+1) ≤ k i) (hm : ∀ i, delay h * (m i+1) ≤ j i)
    (hu : ∀ i, k i + latticeRadius (u i) ≤ j i)
    (hf : ∀ i, ReadsBox (l i) (F i))
    (hu' : ∀ i, ReadsBox (m i) (shiftA A Y (n • u i) (F i)))
    (hx : ∀ i, ReadsBox (m i) (G i)) (ht : ∀ i, Outside (n • u i) (size n (k i)) (G i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G)
    (hU : s.coarse.Rows (fun i => shiftA A Y (n • u i) (F i)))
    (hV : s.coarse.Rows (fun i => shiftA A Y (u i) (reverse w a q T (F i)))) :
    s.Rows (fun i => residual (reverse w a q T) n (u i) (F i) (G i)) := by
  let _ : Nonempty Y := ⟨a⟩
  refine Scale.upgrade (((hU.prod hG).map h.continuous).sub (hV.prod (hG.map h.continuous))) ?_
  let v := Prod.fst (α := ι) (β := Site → Y)
  exact local_residual_value h hg hc ho (hs.pull v) (hj.pull v)
    (fun z => hk (v z)) (fun z => hm (v z)) (fun z => hu (v z)) (fun z => hf (v z))
    (fun z => hu' (v z)) (fun z => hx (v z)) (fun z => ht (v z)) (hF.pull v)
    (hG.pull v) (hU.pull v) Prod.snd

end UniqueCFT.Report.Arc.Separation
end
