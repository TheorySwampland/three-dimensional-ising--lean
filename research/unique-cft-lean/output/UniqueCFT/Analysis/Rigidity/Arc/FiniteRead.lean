module

public import UniqueCFT.Analysis.Rigidity.Arc.FiniteArc

/-! Every local complex test on the equations restricts to a real
algebra map into jets with real constant term. A test valid for
arbitrary such maps therefore applies to each complex test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.QuotientRing

open MvPowerSeries IsLocalRing
open scoped Classical

variable {σ : Type} (f : σ → MvPowerSeries σ ℝ) (N : ℕ) {n : ℕ}
    (φ : MvPowerSeries σ ℂ →ₐ[ℂ] Jet ℂ n) (hn : n ≤ N) (hl : IsLocalHom φ)
    (hf : ∀ i, φ (complexSeries σ (f i)) = 0)

include hl in
theorem restricted_constant (p : MvPowerSeries σ ℝ) :
    Jet.constant ℂ n (restricted φ p) = ((constantCoeff p : ℝ) : ℂ) := by
  have hp : p - algebraMap ℝ (MvPowerSeries σ ℝ) (constantCoeff p) ∈
      maximalIdeal (MvPowerSeries σ ℝ) := by
    rw [maximal_series,map_sub,←c_eq_algebraMap,constantCoeff_C,sub_self]
  have hx := restricted_maximal φ hl hp
  rw [Jet.maximal_eq] at hx
  change Jet.constant ℂ n (restricted φ (p - algebraMap ℝ _ (constantCoeff p))) = 0 at hx
  rw [map_sub,AlgHom.commutes,map_sub,IsScalarTower.algebraMap_apply ℝ ℂ,
    (Jet.constant ℂ n).commutes,sub_eq_zero] at hx
  exact hx

def evaluate : QuotientRing σ f N →ₐ[ℝ] RealJet n :=
  (arc f N φ hn hl hf).codRestrict (realForm n) fun x => by
    obtain ⟨p,rfl⟩ := read_surjective f N x
    change (Jet.constant ℂ n (restricted φ p)).im = 0
    rw [restricted_constant φ hl,Complex.ofReal_im]

@[simp] theorem evaluate_val (x : QuotientRing σ f N) :
    (evaluate f N φ hn hl hf x).val = arc f N φ hn hl hf x := rfl

theorem evaluate_residue (h : ∀ i, constantCoeff (f i) = 0) (x : QuotientRing σ f N) :
    RealJet.residue n (evaluate f N φ hn hl hf x) = residue f N h x := by
  obtain ⟨p,rfl⟩ := read_surjective f N x
  change (Jet.constant ℂ n (restricted φ p)).re = constantCoeff p
  rw [restricted_constant φ hl,Complex.ofReal_re]

theorem test_zero {x : QuotientRing σ f N}
    (h : ∀ ψ : QuotientRing σ f N →ₐ[ℝ] RealJet n, ψ x = 0) :
    arc f N φ hn hl hf x = 0 := by
  rw [←evaluate_val]
  exact congrArg Subtype.val (h _)

end UniqueCFT.Rigidity.Arc.QuotientRing
end
