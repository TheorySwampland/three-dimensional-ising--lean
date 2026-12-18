module

public import StressTensor.Shear.Matrix.Geometry
import Mathlib.Tactic.Ring

/-! A bounded exterior reading holds all fixed insertions. The same
reading works on every smaller collection of cuts in the reserved balls. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x y m : Space μ} {S C : Finset (Point 2)} {l : List (Point 2)}
    {F : Ambient μ}

/-- The matrix element away from the moving inserts is realized by
multiplication against one bounded, local function. -/
structure Context (x y m : Space μ) (l : List (Point 2)) (C : Finset (Point 2))
    (b : ℝ) (F : Ambient μ) : Prop where
  pos : 0 < b
  bounded : Bounded F
  away : ∀ c ∈ C, F ∈ localSpace μ (outsideAt c b)
  eval : ∀ (k : List (Point 2)) {r : ℝ}, Placed C k.toFinset b r →
    matrix hμ hs x y m (k ++ l) =
      ∫ ω, (∏ z ∈ k.toFinset, point hμ hs m z r ω) * F ω ∂μ.toMeasure

theorem slot_away (x y m : Space μ) (hd : Disjoint S C)
    (ha : Fits (S ∪ C) (uniform b R)) {c : Point 2} (hc : c ∈ C) (i : Option S) :
    slot hμ hs x y m S (uniform b R) i ∈ localSpace μ (outsideAt c b) := by
  cases i with
  | none =>
    have ho : radius c + b ≤ R := ha.outer c (Finset.mem_union_right _ hc)
    have he : outside R ⊆ outsideAt c b := by
      rw [← outsideAt_zero]
      exact outsideAt_subset (by rw [sub_zero,add_comm]; exact ho)
    exact localSpace_mono μ he (outer_outside hs y ha.limit)
  | some z =>
    have hn : c ≠ z.val := fun h => Finset.disjoint_left.mp hd z.property (h ▸ hc)
    have he : b+b ≤ radius (c-z.val) := ha.apart c (Finset.mem_union_right _ hc)
      z.val (Finset.mem_union_left _ z.property) hn
    exact localSpace_mono μ (separated_ball he)
      (insertion_inside hμ hs x m z.val (ha.shrink.positive z.val z.property))

theorem fixed_context (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (hd : Disjoint S C) (ha : Fits (S ∪ C) (uniform b R)) :
    ∃ F : Ambient μ, Bounded F ∧ (∀ c ∈ C, F ∈ localSpace μ (outsideAt c b)) ∧
      F =ᵐ[μ.toMeasure] fun ω =>
        (∏ q ∈ S, insertion hμ hcf.1 x m q b ω) * outer hcf.1 y R ω := by
  let f := slot hμ hcf.1 x y m S (uniform b R)
  have hu : ∀ i, Bounded (f i) := slot_bounded hμ hcf hx hy hm S _
  obtain ⟨G,hG,hU⟩ := bounded_product Finset.univ f hu
  refine ⟨G,?_,fun c hc => hU _ (fun i _ => slot_away hμ hcf.1 x y m hd ha hc i),?_⟩
  · unfold Bounded at hu
    choose B hB using hu
    refine ⟨∏ i, B i,?_⟩
    filter_upwards [hG,bounded_product_bound Finset.univ f B hB] with ω hg hb
    rw [hg]
    exact hb
  refine hG.trans (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Fintype.prod_option,mul_comm]
  exact congrArg (· * outer hcf.1 y R ω)
    (Finset.prod_coe_sort S (fun q => insertion hμ hcf.1 x m q b ω))

theorem context (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (hd : Disjoint (insert 0 l.toFinset) C) :
    ∃ b F, Context hμ hcf.1 x y m l C b F := by
  let S := insert 0 l.toFinset
  obtain ⟨b,R,hb,ha⟩ := uniform_exists (S ∪ C)
  obtain ⟨F,hF,hG,he⟩ := fixed_context hμ hcf hx hy hm hd ha
  refine ⟨b,F,hb,hF,hG,?_⟩
  intro k r hk
  have hdis := hk.disjoint hd ha
  have hunion : insert 0 (k ++ l).toFinset = S ∪ k.toFinset := by
    ext q
    simp [S,or_assoc,or_comm]
  rw [matrix,hunion,value_eq hμ hcf hx hy hm (hk.fits hd ha),moment_formula]
  refine integral_congr_ae ?_
  filter_upwards [he] with ω hw
  rw [hw,Finset.prod_union hdis]
  have ho : (∏ q ∈ S, insertion hμ hcf.1 x m q ((overlay S b R r).width q) ω) =
      ∏ q ∈ S, insertion hμ hcf.1 x m q b ω := by
    exact Finset.prod_congr rfl fun q hq => by simp only [overlay,ite_eq_left hq]
  have hi : (∏ q ∈ k.toFinset, insertion hμ hcf.1 x m q ((overlay S b R r).width q) ω) =
      ∏ q ∈ k.toFinset, point hμ hcf.1 m q r ω := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have hn : q ∉ S := Finset.disjoint_right.mp hdis hq
    have hz : q ≠ 0 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
    simp only [overlay,ite_eq_right hn,insertion,ite_eq_right hz]
  rw [ho,hi,mul_comm (∏ q ∈ S, insertion hμ hcf.1 x m q b ω),mul_assoc]
  rfl

variable {hμ hs} in
theorem Context.empty (h : Context hμ hs x y m l C b F) :
    matrix hμ hs x y m l = ∫ ω, F ω ∂μ.toMeasure := by
  have hp : Placed C [].toFinset b 1 := ⟨one_pos,by simp,by simp⟩
  simpa using h.eval [] hp

end StressTensor.Shear.Element
end
