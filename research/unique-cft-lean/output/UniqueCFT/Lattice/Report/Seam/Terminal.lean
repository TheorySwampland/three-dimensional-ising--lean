module

public import UniqueCFT.Lattice.Report.Seam.Deep
public import UniqueCFT.Lattice.Report.Reveal
public import UniqueCFT.Lattice.Report.Collar.PinnedCut
import Mathlib.Tactic.Ring

/-! The terminal wall is a hard record. Conditioning on it cancels the
exterior weight, even if the unconstrained factors are not normalized. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder)
open Collar (pin pin_local joint joint_cylinder cut_predict)
open scoped Classical

variable {ν : CriticalState} {S A T J C : Finset Site} {D : ℕ}
    {K : Site → SpinConfiguration → ℝ} {p f X Y : SpinConfiguration → ℝ}

private theorem joint_pin (hd : Disjoint S A) (u : Pattern S) (w : Pattern A)
    (σ : SpinConfiguration) :
    pin (joint hd u w) σ = pin u σ * pin w σ := by
  have he : readPattern (S ∪ A) σ = joint hd u w ↔
      readPattern S σ = u ∧ readPattern A σ = w := by
    change σ ∈ cylinder (joint hd u w) ↔ σ ∈ cylinder u ∩ cylinder w
    rw [joint_cylinder]
  by_cases hs : readPattern S σ = u <;> by_cases ha : readPattern A σ = w <;>
    simp [pin,he,hs,ha]

/-- Combine pins on any finite collection of distinct cells. -/
theorem factors_pin (h : ∀ z ∈ J, ∃ w : Pattern (cell D z), K z = pin w) :
    ∃ w : Pattern (J.biUnion (cell D)), factors J K = pin w := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false, ?_⟩
    funext σ
    have he : readPattern ((∅ : Finset Site).biUnion (cell D)) σ = fun _ => false := by
      funext i
      have hi := i.property
      simp at hi
    simp only [factors,Finset.prod_empty,pin,he,ite_true]
  | @insert z J hz ih =>
    obtain ⟨w,hw⟩ := h z (Finset.mem_insert_self _ _)
    obtain ⟨u,hu⟩ := ih fun _ hj => h _ (Finset.mem_insert_of_mem hj)
    have hd : Disjoint (cell D z) (J.biUnion (cell D)) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hj
      exact hz ((cell_unique hi hij).symm ▸ hj)
    rw [Finset.biUnion_insert]
    refine ⟨joint hd w u, ?_⟩
    funext σ
    rw [joint_pin, ← hw, ← hu]
    exact Finset.prod_insert (f := fun j => K j σ) hz

private theorem cut_value (h : Entropy.Transfer.Separates ν.val S A T) (w : Pattern A)
    (hp : SpinLocal S p) (hx : SpinLocal T X) :
    (∫ σ, p σ * (X σ * pin w σ) ∂ν.val.toMeasure) =
      (∫ σ in cylinder w, X σ ∂ν.val.toMeasure) * recordPrediction ν.val S A p (extendSpin A w) := by
  rw [cut_predict ν h hp hx (pin_local w),
    ← pin_mul_local ν w X (recordPrediction_local ν.val S A p),
    ← Collar.pin_integral ν w]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

private theorem weighted_cut (h : Entropy.Transfer.Separates ν.val S A T) (w : Pattern A)
    (hp : SpinLocal S p) (hf : SpinLocal S f) (hx : SpinLocal T X)
    (hp' : 0 < ∫ σ, p σ * (X σ * pin w σ) ∂ν.val.toMeasure) :
    weightedMean ν (fun σ => p σ * (X σ * pin w σ)) f =
      recordPrediction ν.val S A (fun σ => p σ * f σ) (extendSpin A w) /
        recordPrediction ν.val S A p (extendSpin A w) := by
  rw [cut_value h w hp hx] at hp'
  unfold weightedMean
  simp_rw [mul_right_comm (p _) (X _ * pin w _) (f _)]
  rw [cut_value h w (hp.mul hf) hx, cut_value h w hp hx,
    mul_div_mul_left _ _ (left_ne_zero_of_mul hp'.ne')]

private theorem factors_split (J : Finset Site) (K : Site → SpinConfiguration → ℝ)
    (σ : SpinConfiguration) :
    factors J K σ =
      (factors ((J \ deep J) \ wall J) K σ * factors (wall J) K σ) * factors (deep J) K σ := by
  have hd : deep J ⊆ J := fun _ hz => (mem_deep.mp hz).1
  have hw : wall J ⊆ J \ deep J := by
    intro z hz
    obtain ⟨hj,_,hn⟩ := mem_wall.mp hz
    exact Finset.mem_sdiff.mpr ⟨hj,fun h => hn (mem_deep.mp h).2⟩
  unfold factors
  rw [Finset.prod_sdiff hw, Finset.prod_sdiff hd]

/-- Once the entire wall is pinned, any two exterior weights give
identical readings in the deep region if their masses are positive. -/
theorem terminal (ν : CriticalState) (hD : 0 < D) (J C : Finset Site)
    (hC : ∀ i ∈ C, i ∉ J.biUnion (cell D))
    (K : Site → SpinConfiguration → ℝ)
    (hk : ∀ z ∈ J, SpinLocal (cell D z) (K z))
    (hw : ∀ z ∈ wall J, ∃ w : Pattern (cell D z), K z = pin w)
    (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (lf : SpinLocal ((deep J).biUnion (cell D)) f)
    (hx : 0 < ∫ σ, X σ * factors J K σ ∂ν.val.toMeasure)
    (hy : 0 < ∫ σ, Y σ * factors J K σ ∂ν.val.toMeasure) :
    weightedMean ν (fun σ => X σ * factors J K σ) f =
      weightedMean ν (fun σ => Y σ * factors J K σ) f := by
  obtain ⟨w,h⟩ := factors_pin hw
  let O := (J \ deep J) \ wall J
  have lp : SpinLocal ((deep J).biUnion (cell D)) (factors (deep J) K) :=
    factors_local fun _ hz => hk _ (mem_deep.mp hz).1
  have lo : SpinLocal (O.biUnion (cell D)) (factors O K) :=
    factors_local fun _ hz => hk _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
  have he (W : SpinConfiguration → ℝ) :
      (fun σ => W σ * factors J K σ) =
        fun σ => factors (deep J) K σ * ((factors O K σ * W σ) * pin w σ) := by
    funext σ
    rw [factors_split J, h]
    unfold O
    ring
  rw [he X] at hx
  rw [he Y] at hy
  rw [he X, he Y]
  have sep := separates_deep ν hD J C hC
  exact (weighted_cut sep w lp lf (lo.product lx) hx).trans
    (weighted_cut sep w lp lf (lo.product ly) hy).symm

end UniqueCFT.Report.Seam
end
