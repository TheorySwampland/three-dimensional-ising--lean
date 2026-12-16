module

public import UniqueCFT.Analysis.Rigidity.Arc.Quotient
public import UniqueCFT.Analysis.Rigidity.Arc.RealForm

/-! Evaluate the fixed finite quotient along a local complex arc.
The equations and the common power of the maximal ideal are both
killed, without choosing any additional lift of the arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries IsLocalRing
open scoped Classical

variable {σ : Type}

def complexSeries (σ : Type) : MvPowerSeries σ ℝ →ₐ[ℝ] MvPowerSeries σ ℂ :=
  mapAlgHom (Algebra.ofId ℝ ℂ)

@[simp] theorem complexSeries_constant (p : MvPowerSeries σ ℝ) :
    constantCoeff (complexSeries σ p) = ((constantCoeff p : ℝ) : ℂ) := rfl

@[simp] theorem complexSeries_X (i : σ) : complexSeries σ (X i) = X i :=
  MvPowerSeries.map_X _ _

namespace QuotientRing

variable (f : σ → MvPowerSeries σ ℝ) (N : ℕ) {n : ℕ}
    (φ : MvPowerSeries σ ℂ →ₐ[ℂ] Jet ℂ n)

def restricted : MvPowerSeries σ ℝ →ₐ[ℝ] Jet ℂ n :=
  (φ.restrictScalars ℝ).comp (complexSeries σ)

theorem restricted_maximal (hl : IsLocalHom φ) :
    maximalIdeal (MvPowerSeries σ ℝ) ≤
      (maximalIdeal (Jet ℂ n)).comap (restricted φ) := by
  intro p hp
  change ¬IsUnit (φ (complexSeries σ p))
  intro hu
  have he := isUnit_constantCoeff _ (isUnit_of_map_unit φ _ hu)
  exact he.ne_zero (by rw [complexSeries_constant,maximal_series.mp hp,Complex.ofReal_zero])

theorem restricted_tail (hn : n ≤ N) (hl : IsLocalHom φ) :
    maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤ RingHom.ker (restricted φ).toRingHom := by
  refine le_trans (Ideal.pow_le_pow_right (Nat.succ_le_succ hn)) ?_
  refine le_trans (Ideal.pow_right_mono (restricted_maximal φ hl) (n+1)) ?_
  refine le_trans (Ideal.le_comap_pow (restricted φ) (K := maximalIdeal (Jet ℂ n)) (n+1)) ?_
  rw [Jet.maximal_nil]
  exact fun _ hx => hx

def arc (hn : n ≤ N) (hl : IsLocalHom φ) (hf : ∀ i, φ (complexSeries σ (f i)) = 0) :
    QuotientRing σ f N →ₐ[ℝ] Jet ℂ n :=
  Ideal.Quotient.liftₐ (cutoff f N) (restricted φ) (by
    have he : Ideal.span (Set.range f) ≤ RingHom.ker (restricted φ).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hf i
    exact fun _ hp => (sup_le he (restricted_tail N φ hn hl)) hp)

theorem arc_read (hn : n ≤ N) (hl : IsLocalHom φ) (hf : ∀ i, φ (complexSeries σ (f i)) = 0)
    (p : MvPowerSeries σ ℝ) :
    arc f N φ hn hl hf (read f N p) = φ (complexSeries σ p) := rfl

def representative (x : QuotientRing σ f N) : MvPowerSeries σ ℝ :=
  (read_surjective f N x).choose

@[simp] theorem read_representative (x : QuotientRing σ f N) :
    read f N (representative f N x) = x := (read_surjective f N x).choose_spec

def complexLift (x : QuotientRing σ f N) : MvPowerSeries σ ℂ :=
  complexSeries σ (representative f N x)

theorem lift_constant (h : ∀ i, constantCoeff (f i) = 0) (x : QuotientRing σ f N) :
    constantCoeff (complexLift f N x) = (residue f N h x : ℂ) := by
  rw [complexLift,complexSeries_constant,←residue_read f N h,read_representative]

theorem arc_lift (hn : n ≤ N) (hl : IsLocalHom φ) (hf : ∀ i, φ (complexSeries σ (f i)) = 0)
    (x : QuotientRing σ f N) : φ (complexLift f N x) = arc f N φ hn hl hf x := by
  rw [complexLift,←arc_read f N φ hn hl hf,read_representative]

end QuotientRing
end UniqueCFT.Rigidity.Arc
end
