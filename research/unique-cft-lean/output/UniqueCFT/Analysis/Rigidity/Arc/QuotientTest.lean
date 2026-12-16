module

public import UniqueCFT.Analysis.Rigidity.Arc.Series
public import UniqueCFT.Analysis.Rigidity.Arc.FiniteRead

/-! A single real matrix in the finite residual quotient supplies all
the complex jet tests up to its order. Its lift to complex power series
need not respect multiplication, since the comparison is made after
applying the test homomorphism. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPowerSeries Module
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (F : E → E)

def realResidual (i : ι) : MvPowerSeries ι ℝ :=
  Approx.taylor (Approx.series (residual b F i))

def realColumn (i j : ι) : MvPowerSeries ι ℝ :=
  Approx.taylor (Approx.series (column b F i j))

abbrev EntryRing (N : ℕ) := QuotientRing ι (realResidual b F) N

theorem residual_constant (hz : F 0 = 0) (i : ι) :
    constantCoeff (realResidual b F i) = 0 := by
  simp [realResidual,Approx.constantCoeff_taylor_series,residual,hz]

def entryProduct {N : ℕ} (A : ι → ι → EntryRing b F N) (i j : ι) : EntryRing b F N :=
  ∑ k, A i k * read (realResidual b F) N (realColumn b F k j)

def QuotientTest (B : E →L[ℝ] E →L[ℝ] ℝ) (hz : F 0 = 0) : Prop :=
  ∀ N : ℕ, ∃ A : ι → ι → EntryRing b F N,
    (∀ i j, residue (realResidual b F) N (residual_constant b F hz) (A i j) =
      B (b j) (b i)) ∧
    ∀ n ≤ N, ∀ ψ : EntryRing b F N →ₐ[ℝ] RealJet n, ∀ i j,
      ψ (entryProduct b F A i j) = ψ (entryProduct b F A j i)

theorem arc_product {N n : ℕ} (A : ι → ι → EntryRing b F N)
    (φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n) (hn : n ≤ N)
    (hl : IsLocalHom φ) (hf : ∀ i, φ (complexSeries ι (realResidual b F i)) = 0)
    (i j : ι) :
    φ (∑ k, complexLift (realResidual b F) N (A i k) * scalar (column b F k j)) =
      arc (realResidual b F) N φ hn hl hf (entryProduct b F A i j) := by
  change φ (∑ k, complexLift (realResidual b F) N (A i k) *
    complexSeries ι (realColumn b F k j)) = _
  simp only [entryProduct,map_sum,map_mul,arc_lift (realResidual b F) N φ hn hl hf,
    arc_read (realResidual b F) N φ hn hl hf]

theorem PairingTest.of_quotient {F : E → E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hz : F 0 = 0) (h : QuotientTest b F B hz) : PairingTest b F B := by
  intro N
  obtain ⟨A,hc,ha⟩ := h N
  refine ⟨fun i j => complexLift (realResidual b F) N (A i j),?_,?_⟩
  · intro i j
    rw [lift_constant _ _ (residual_constant b F hz),hc]
  intro n hn φ hl hf i j
  rw [map_sub,sub_eq_zero,arc_product b F A φ hn hl hf,arc_product b F A φ hn hl hf]
  exact congrArg (fun x : RealJet n => x.val)
    (ha n hn (evaluate (realResidual b F) N φ hn hl hf) i j)

end UniqueCFT.Rigidity.Arc
end
