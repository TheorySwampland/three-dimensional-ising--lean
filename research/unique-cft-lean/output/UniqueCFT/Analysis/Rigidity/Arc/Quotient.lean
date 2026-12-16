module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Basic.Real.Basic

/-! The finite-order local equations are imposed before choosing an
arc. The cutoff ideal is the full power of the maximal ideal, so the
residue algebra has nilpotence order at most N+1 independent of the
number of variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries IsLocalRing
open scoped Classical

variable {σ : Type}

def cutoff (f : σ → MvPowerSeries σ ℝ) (N : ℕ) : Ideal (MvPowerSeries σ ℝ) :=
  Ideal.span (Set.range f) ⊔ maximalIdeal (MvPowerSeries σ ℝ)^(N+1)

abbrev QuotientRing (σ : Type) (f : σ → MvPowerSeries σ ℝ) (N : ℕ) :=
  MvPowerSeries σ ℝ ⧸ cutoff f N

namespace QuotientRing

variable (f : σ → MvPowerSeries σ ℝ) (N : ℕ)

def read : MvPowerSeries σ ℝ →ₐ[ℝ] QuotientRing σ f N :=
  Ideal.Quotient.mkₐ ℝ (cutoff f N)

theorem read_surjective : Function.Surjective (read f N) := Ideal.Quotient.mk_surjective

theorem read_zero (p : MvPowerSeries σ ℝ) : read f N p = 0 ↔ p ∈ cutoff f N :=
  Ideal.Quotient.eq_zero_iff_mem

theorem read_kill (i : σ) : read f N (f i) = 0 :=
  (read_zero f N _).mpr ((le_sup_left : Ideal.span (Set.range f) ≤ cutoff f N)
    (Ideal.subset_span ⟨i,rfl⟩))

theorem read_tail : maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤
    RingHom.ker (read f N).toRingHom :=
  fun p hp => (read_zero f N p).mpr ((le_sup_right :
    maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤ cutoff f N) hp)

theorem maximal_series {p : MvPowerSeries σ ℝ} :
    p ∈ maximalIdeal (MvPowerSeries σ ℝ) ↔ constantCoeff p = 0 := by
  change ¬ IsUnit p ↔ _
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]

theorem cutoff_maximal (h : ∀ i, constantCoeff (f i) = 0) :
    cutoff f N ≤ maximalIdeal (MvPowerSeries σ ℝ) := by
  refine sup_le (Ideal.span_le.mpr ?_) (Ideal.pow_le_self (Nat.succ_ne_zero N))
  rintro _ ⟨i,rfl⟩
  exact maximal_series.mpr (h i)

def origin (σ : Type) : MvPowerSeries σ ℝ →ₐ[ℝ] ℝ where
  __ := constantCoeff
  commutes' r := constantCoeff_C r

def residue (h : ∀ i, constantCoeff (f i) = 0) : QuotientRing σ f N →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ _ (origin σ) fun _ hp =>
    maximal_series.mp (cutoff_maximal f N h hp)

theorem residue_read (h : ∀ i, constantCoeff (f i) = 0) (p : MvPowerSeries σ ℝ) :
    residue f N h (read f N p) = constantCoeff p := rfl

theorem residue_nil (h : ∀ i, constantCoeff (f i) = 0) :
    (RingHom.ker (residue f N h).toRingHom)^(N+1) = ⊥ := by
  have he : RingHom.ker (residue f N h).toRingHom =
      Ideal.map (read f N) (maximalIdeal (MvPowerSeries σ ℝ)) := by
    ext x
    obtain ⟨p,rfl⟩ := read_surjective f N x
    constructor
    · intro hp
      exact Ideal.mem_map_of_mem _ (maximal_series.mpr hp)
    intro hp
    obtain ⟨q,hq,he⟩ := (Ideal.mem_map_iff_of_surjective _ (read_surjective f N)).mp hp
    rw [←he]
    exact maximal_series.mp hq
  rw [he,←Ideal.map_pow]
  exact (Ideal.map_eq_bot_iff_le_ker (read f N)).mpr (read_tail f N)

end QuotientRing
end UniqueCFT.Rigidity.Arc
end
