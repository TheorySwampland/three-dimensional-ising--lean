module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! An infinitesimal isometry on the span of a finite family. Derivative
uniqueness handles all linear relations among the family members. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Index n → E)

def componentSpan : Submodule ℝ E := Submodule.span ℝ (Set.range T)

instance componentSpan_finite : FiniteDimensional ℝ (componentSpan T) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range T)

def component (v : Index n) : componentSpan T :=
  ⟨T v, Submodule.subset_span (Set.mem_range_self v)⟩

theorem component_induction (P : componentSpan T → Prop) (h : ∀ v, P (component T v))
    (h₀ : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℝ) x, P x → P (r • x)) (x : componentSpan T) : P x := by
  refine Submodule.span_induction (p := fun y hy => P ⟨y, hy⟩) ?_ h₀ ?_ ?_ x.property
  · rintro _ ⟨v, rfl⟩
    exact h v
  · exact fun x y hx hy => ha ⟨x, hx⟩ ⟨y, hy⟩
  · exact fun r x hx => hs r ⟨x, hx⟩

theorem component_ext (L M : componentSpan T →ₗ[ℝ] componentSpan T)
    (h : ∀ v, L (component T v) = M (component T v)) (x : componentSpan T) : L x = M x := by
  refine component_induction T (fun y => L y = M y) h ?_ ?_ ?_ x
  · rw [map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]
  · intro r y hy
    rw [map_smul, map_smul, hy]

/-- The prescribed derivatives on the components extend to a skew
endomorphism, even if the family is linearly dependent. -/
theorem span_generator (U : ℝ → E →ₗᵢ[ℝ] E) (hz : ∀ x, U 0 x = x)
    (D : Index n → componentSpan T)
    (h : ∀ v, HasDerivAt (fun t => U t (T v)) (D v).val 0) :
    ∃ L : componentSpan T →ₗ[ℝ] componentSpan T,
      (∀ x : componentSpan T, HasDerivAt (fun t => U t x.val) (L x).val 0) ∧
      (∀ x y, ⟪L x, y⟫ = -⟪x, L y⟫) ∧ ∀ v, L (component T v) = D v := by
  have hd (x : componentSpan T) :
      ∃ y : componentSpan T, HasDerivAt (fun t => U t x.val) y.val 0 := by
    refine component_induction T
      (fun z => ∃ y : componentSpan T, HasDerivAt (fun t => U t z.val) y.val 0)
      (fun v => ⟨D v, h v⟩) ?_ ?_ ?_ x
    · exact ⟨0, by simpa using hasDerivAt_const (0 : ℝ) (0 : E)⟩
    · rintro y z ⟨w, hw⟩ ⟨q, hq⟩
      exact ⟨w + q, by simpa only [Submodule.coe_add, map_add] using hw.fun_add hq⟩
    · rintro r y ⟨w, hw⟩
      exact ⟨r • w, by simpa only [Submodule.coe_smul, map_smul] using hw.fun_const_smul r⟩
  choose f hf using hd
  let L : componentSpan T →ₗ[ℝ] componentSpan T := {
    toFun := f
    map_add' := fun x y => Subtype.ext ((hf (x + y)).unique
      (by simpa only [Submodule.coe_add, map_add] using (hf x).fun_add (hf y)))
    map_smul' := fun r x => Subtype.ext ((hf (r • x)).unique
      (by simpa only [RingHom.id_apply, Submodule.coe_smul, map_smul] using
        (hf x).fun_const_smul r)) }
  refine ⟨L, hf, ?_, fun v => Subtype.ext ((hf (component T v)).unique (h v))⟩
  intro x y
  have ht := (hf x).inner ℝ (hf y)
  simp only [LinearIsometry.inner_map_map, hz] at ht
  exact eq_neg_of_add_eq_zero_right (ht.unique (hasDerivAt_const (0 : ℝ) ⟪x.val, y.val⟫))

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
