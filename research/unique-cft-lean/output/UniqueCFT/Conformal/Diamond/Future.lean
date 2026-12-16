module

public import UniqueCFT.Conformal.Diamond.FutureCore
public import UniqueCFT.Conformal.Diamond.FutureStandard
public import UniqueCFT.Conformal.Modular.Translation
import Mathlib.Tactic.Linarith

/-! A closed future displacement, including a null displacement,
takes the open future cone into itself. This supplies the geometric
half-sided hypothesis of Borchers covariance in the actual GNS net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open GNS.Spectrum
open UniqueCFT.Geometry.Wedge (conjugate)

theorem closed_smul {x : Point 2} (hx : x ∈ closedFutureCone 2)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ closedFutureCone 2 := by
  refine ⟨mul_nonneg ht hx.1,?_⟩
  have hs := hx.2
  rw [square_eq] at hs ⊢
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact (show -(t ^ 2 * x 0 ^ 2) + t ^ 2 * ∑ i : Fin 2, x i.succ ^ 2 =
      t ^ 2 * (-(x 0 ^ 2) + ∑ i : Fin 2, x i.succ ^ 2) by ring).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs)

theorem add_closed {x y : Point 2}
    (hx : x ∈ openFutureCone 2) (hy : y ∈ closedFutureCone 2) :
    x + y ∈ openFutureCone 2 := by
  have hp : ![y 0,-y 1,-y 2] ∈ closedFutureCone 2 := by
    refine ⟨hy.1,?_⟩
    simpa [square_eq,Fin.sum_univ_two] using hy.2
  have h := future_pair (x := x) ⟨hx.1.le,hx.2.le⟩ hp
  simp [Fin.sum_univ_succ] at h
  refine ⟨add_pos_of_pos_of_nonneg hx.1 hy.1,?_⟩
  have hs := hx.2
  have ht := hy.2
  simp [square_eq,Fin.sum_univ_two] at hs ht ⊢
  linarith only [hs,ht,h]

theorem half (R : WightmanFamily 2) {e : Point 2}
    (he : e ∈ closedFutureCone 2) (t : ℝ) (ht : 0 ≤ t) :
    conjugate (GNS.translationUnitary R (t • e)) (Magnetic.futureAlgebra R) ≤
      Magnetic.futureAlgebra R := by
  unfold Magnetic.futureAlgebra
  rw [Edge.localAlg_translation]
  apply Edge.localAlg_mono
  rintro _ ⟨x,hx,rfl⟩
  exact add_closed hx (closed_smul he ht)

end UniqueCFT.Diamond.Future
end
