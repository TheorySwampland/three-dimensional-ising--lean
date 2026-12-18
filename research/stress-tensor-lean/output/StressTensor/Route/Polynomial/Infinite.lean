module

public import StressTensor.Route.Polynomial.Limit
public import StressTensor.Route.Positive
import NonzeroQFT.FreeState

/-! Cylinder observables in the folded coordinates, at infinite volume.
Positivity is imposed on all sufficiently large free boxes. The second
class consists of arbitrary functions of finitely many squared channels,
whose signs need not be positive. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter QFTModel.Ising3D UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)

def Yinf (f : Fold) (x : Site) (i : Color) (σ : SpinConfiguration) : ℝ :=
  channel (spinValue σ x) (spinValue σ (f.s x)) (spinValue σ (f.t x))
    (spinValue σ (f.s (f.t x))) i

theorem Yinf_extend {f : Fold} {R : ℕ} {x : Site} (hx : x ∈ box R) (i : Color)
    (σ : BoxConfig R) : Yinf f x i (extend R σ) = Y f R x i σ := by
  simp only [Yinf, Y, extend_localSpin hx, extend_localSpin (f.box_s hx),
    extend_localSpin (f.box_t hx), extend_localSpin (f.box_s (f.box_t hx))]

theorem Yinf_local (f : Fold) (x : Site) (i : Color) :
    SpinLocal (orbit f.s f.t x) (Yinf f x i) := by
  intro σ τ h
  simp only [Yinf, spinValue, h x (by simp [orbit]), h (f.s x) (by simp [orbit]),
    h (f.t x) (by simp [orbit]), h (f.s (f.t x)) (by simp [orbit])]

structure InfiniteGood (f : Fold) (F : SpinConfiguration → ℝ) : Prop where
  finite : ∃ S, SpinLocal S F
  finite_good : ∀ᶠ R in atTop, Good f R (fun σ => F (extend R σ))

def ReadsSquares (f : Fold) (F : SpinConfiguration → ℝ) : Prop :=
  ∃ S : Finset Site, ∀ σ τ : SpinConfiguration,
    (∀ x ∈ S, f.accept x → ∀ i : Color, Yinf f x i σ ^ 2 = Yinf f x i τ ^ 2) → F σ = F τ

variable {f : Fold} {F G : SpinConfiguration → ℝ} {ι : Type*}

namespace InfiniteGood

theorem const {c : ℝ} (hc : 0 ≤ c) : InfiniteGood f (fun _ => c) :=
  ⟨⟨∅, fun _ _ _ => rfl⟩, .of_forall fun _ => .const hc⟩

theorem atom {x : Site} (hx : f.accept x) (i : Color) : InfiniteGood f (Yinf f x i) := by
  refine ⟨⟨_, Yinf_local _ _ _⟩, ?_⟩
  filter_upwards [eventually_subset_box {x}] with R hR
  have h : x ∈ box R := hR (Finset.mem_singleton_self x)
  simp only [Yinf_extend h]
  exact .atom ⟨hx, h⟩ i

theorem add (hf : InfiniteGood f F) (hg : InfiniteGood f G) :
    InfiniteGood f (fun σ => F σ + G σ) := by
  obtain ⟨S, hs⟩ := hf.finite
  obtain ⟨T, ht⟩ := hg.finite
  refine ⟨⟨S ∪ T, fun σ τ h => ?_⟩, (hf.finite_good.and hg.finite_good).mono
    (fun _ h => h.1.add h.2)⟩
  exact congrArg₂ (· + ·) (hs σ τ (fun _ hi => h _ (Finset.mem_union_left _ hi)))
    (ht σ τ (fun _ hi => h _ (Finset.mem_union_right _ hi)))

theorem mul (hf : InfiniteGood f F) (hg : InfiniteGood f G) :
    InfiniteGood f (fun σ => F σ * G σ) := by
  obtain ⟨S, hs⟩ := hf.finite
  obtain ⟨T, ht⟩ := hg.finite
  exact ⟨⟨S ∪ T, (hs.mono Finset.subset_union_left).mul (ht.mono Finset.subset_union_right)⟩,
    (hf.finite_good.and hg.finite_good).mono (fun _ h => h.1.mul h.2)⟩

theorem smul (hf : InfiniteGood f F) {c : ℝ} (hc : 0 ≤ c) :
    InfiniteGood f (fun σ => c * F σ) := (const hc).mul hf

theorem sum (S : Finset ι) {A : ι → SpinConfiguration → ℝ}
    (h : ∀ i ∈ S, InfiniteGood f (A i)) :
    InfiniteGood f (fun σ => ∑ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const le_rfl
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod (S : Finset ι) {A : ι → SpinConfiguration → ℝ}
    (h : ∀ i ∈ S, InfiniteGood f (A i)) :
    InfiniteGood f (fun σ => ∏ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const zero_le_one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end InfiniteGood

namespace ReadsSquares

theorem finite (hf : ReadsSquares f F) : ∃ S : Finset Site, SpinLocal S F := by
  obtain ⟨S, hs⟩ := hf
  refine ⟨S.biUnion (orbit f.s f.t), fun σ τ h => hs σ τ (fun x hx _ i => ?_)⟩
  exact congrArg (· ^ 2) (Yinf_local f x i σ τ
    (fun y hy => h y (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)))

theorem const (c : ℝ) : ReadsSquares f (fun _ => c) := ⟨∅, fun _ _ _ => rfl⟩

theorem atom {x : Site} (hx : f.accept x) (i : Color) :
    ReadsSquares f (fun σ => Yinf f x i σ ^ 2) :=
  ⟨{x}, fun _ _ h => h x (Finset.mem_singleton_self _) hx i⟩

theorem map (hf : ReadsSquares f F) (g : ℝ → ℝ) :
    ReadsSquares f (fun σ => g (F σ)) := by
  obtain ⟨S, hs⟩ := hf
  exact ⟨S, fun _ _ h => congrArg g (hs _ _ h)⟩

theorem map₂ (hf : ReadsSquares f F) (hg : ReadsSquares f G) (g : ℝ → ℝ → ℝ) :
    ReadsSquares f (fun σ => g (F σ) (G σ)) := by
  obtain ⟨S, hs⟩ := hf
  obtain ⟨T, ht⟩ := hg
  exact ⟨S ∪ T, fun σ τ h => congrArg₂ g
    (hs σ τ (fun _ hi => h _ (Finset.mem_union_left _ hi)))
    (ht σ τ (fun _ hi => h _ (Finset.mem_union_right _ hi)))⟩

theorem add (hf : ReadsSquares f F) (hg : ReadsSquares f G) :
    ReadsSquares f (fun σ => F σ + G σ) := hf.map₂ hg (· + ·)

theorem mul (hf : ReadsSquares f F) (hg : ReadsSquares f G) :
    ReadsSquares f (fun σ => F σ * G σ) := hf.map₂ hg (· * ·)

theorem smul (hf : ReadsSquares f F) (c : ℝ) :
    ReadsSquares f (fun σ => c * F σ) := hf.map (c * ·)

theorem sum (S : Finset ι) {A : ι → SpinConfiguration → ℝ}
    (h : ∀ i ∈ S, ReadsSquares f (A i)) :
    ReadsSquares f (fun σ => ∑ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod (S : Finset ι) {A : ι → SpinConfiguration → ℝ}
    (h : ∀ i ∈ S, ReadsSquares f (A i)) :
    ReadsSquares f (fun σ => ∏ i ∈ S, A i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end ReadsSquares
end StressTensor.Route
end
