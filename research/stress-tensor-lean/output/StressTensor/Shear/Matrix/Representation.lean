module

public import StressTensor.Shear.Matrix.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluation at separated points by a fixed inner radius, a fixed
outer radius and a common radius for all magnetic probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y u : Space μ} {S : Finset (Point 2)}
    {n : ℕ} {r R ρ : ℝ} {z : Config 2 n}

def fixed (r R ρ : ℝ) : Cut where
  width q := if q = 0 then r else ρ
  limit := R

theorem fixed_fits (hr : 0 < r) (hR : 0 < R) (hρ : 0 < ρ) (hb : r ≤ R)
    (hi : ∀ q ∈ S, r + ρ ≤ radius q) (ho : ∀ q ∈ S, radius q + ρ ≤ R)
    (hd : ∀ q ∈ S, ∀ w ∈ S, q ≠ w → 2*ρ ≤ radius (q-w)) :
    Fits (insert 0 S) (fixed r R ρ) := by
  have hn (q : Point 2) (hq : q ∈ S) : q ≠ 0 := by
    intro h
    have hh := hi q hq
    rw [h,radius_is_norm,WithLp.toLp_zero,norm_zero] at hh
    exact (add_pos hr hρ).not_ge hh
  refine ⟨fun q _ => ?_,hR,?_,?_⟩
  · simp only [fixed]
    split <;> assumption
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa [fixed,radius_is_norm] using hb
    · simpa [fixed,hn q hq] using ho q hq
  intro q hq w hw hne
  rcases Finset.mem_insert.mp hq with rfl | hq <;>
    rcases Finset.mem_insert.mp hw with rfl | hw
  · exact (hne rfl).elim
  · rw [radius_sub,sub_zero]
    simpa [fixed,hn w hw] using hi w hw
  · rw [sub_zero]
    simpa [fixed,hn q hq,add_comm] using hi q hq
  · simpa [fixed,hn q hq,hn w hw,two_mul] using hd q hq w hw hne

theorem moment_formula (hs : IsScaleCovariant μ Δ) (x y u : Space μ) (b : Cut)
    (S : Finset (Point 2)) :
    moment hμ hs x y u S b = ∫ ω, (∏ q ∈ S, insertion hμ hs x u q (b.width q) ω) *
      outer hs y b.limit ω ∂μ.toMeasure := by
  rw [moment,integralProduct]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp only
  rw [Fintype.prod_option, mul_comm]
  exact congrArg (· * outer hs y b.limit ω) (Finset.prod_coe_sort S
    (fun q => insertion hμ hs x u q (b.width q) ω))

theorem matrix_formula (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    {l : List (Point 2)} (hl : 0 ∉ l) {b : Cut} (hb : Fits (insert 0 l.toFinset) b) :
    matrix hμ hcf.1 x y u l = ∫ ω, profile hcf.1 x (b.width 0) ω *
      ((∏ q ∈ l.toFinset, point hμ hcf.1 u q (b.width q) ω) *
      outer hcf.1 y b.limit ω) ∂μ.toMeasure := by
  rw [matrix,value_eq hμ hcf hx hy hu hb,moment_formula]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  have hz : 0 ∉ l.toFinset := by simpa using hl
  rw [Finset.prod_insert hz,mul_assoc]
  have he : insertion hμ hcf.1 x u 0 (b.width 0) = profile hcf.1 x (b.width 0) := by
    simp [insertion]
  rw [he]
  congr 2
  refine Finset.prod_congr rfl fun q hq => ?_
  have hn : q ≠ 0 := by rintro rfl; exact hz hq
  rw [insertion,ite_eq_right hn]

theorem representation (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hu : Mode hcf.1 Δ u) (z : Config 2 n) (r R ρ : ℝ)
    (hr : 0 < r) (hR : 0 < R) (hρ : 0 < ρ) (hb : r ≤ R)
    (hi : ∀ i, r + ρ ≤ radius (z i)) (ho : ∀ i, radius (z i) + ρ ≤ R)
    (hd : ∀ i j, i ≠ j → 2*ρ ≤ radius (z i-z j)) :
    matrix hμ hcf.1 x y u (List.ofFn z) = ∫ ω, profile hcf.1 x r ω *
      ((∏ i, point hμ hcf.1 u (z i) ρ ω) * outer hcf.1 y R ω) ∂μ.toMeasure := by
  have hn (i : Fin n) : z i ≠ 0 := by
    intro h
    have hh := hi i
    rw [h,radius_is_norm,WithLp.toLp_zero,norm_zero] at hh
    exact (add_pos hr hρ).not_ge hh
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hh := hd i j hne
    rw [hij,sub_self,radius_is_norm,WithLp.toLp_zero,norm_zero] at hh
    exact (mul_pos zero_lt_two hρ).not_ge hh
  have he : (List.ofFn z).toFinset = Finset.univ.image z := by
    ext q
    simp only [List.mem_toFinset,List.mem_ofFn',Set.mem_range,Finset.mem_image,
      Finset.mem_univ,true_and]
  have hz : 0 ∉ List.ofFn z := by
    rw [List.mem_ofFn']
    exact fun ⟨i,hi⟩ => hn i hi
  have hfit : Fits (insert 0 (List.ofFn z).toFinset) (fixed r R ρ) := by
    rw [he]
    refine fixed_fits hr hR hρ hb ?_ ?_ ?_
    · intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact hi i
    · intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact ho i
    intro q hq w hw hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hd i j (fun h => hne (congrArg z h))
  rw [matrix_formula hμ hcf hx hy hu hz hfit,he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Finset.prod_image hinj.injOn]
  simp [fixed,hn]

end StressTensor.Shear.Element
end
