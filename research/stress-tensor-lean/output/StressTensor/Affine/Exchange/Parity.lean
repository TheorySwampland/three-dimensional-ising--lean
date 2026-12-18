module

public import StressTensor.Affine.Exchange.Center
public import UniqueCFT.Lattice.Report.Response.PredictionBound
public import UniqueCFT.Lattice.Mirror.Mixing
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A centered inversion is the product of three coordinate mirrors.
Telescoping the reflected values gives the required extra power of scale
without assuming the reading has a definite character for any one mirror. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory UniqueCFT.Mixing
open UniqueCFT.Report.Response (size size_nonneg)
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le
  reflectSite reflectSite_apply reflectSite_mem_box_iff)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

def EvenSpin (F : Reading) : Prop := ∀ σ, F (fun i => !(σ i)) = F σ

def InversionOdd (o : Site) (F : Reading) : Prop :=
  ∀ σ, F (fun i => σ (o + (o-i))) = -F σ

def pull (o : Site) (i : Fin 3) (F : Reading) : Reading :=
  fun σ => F (σ ∘ siteReflection o i)

def pairing (ν : CriticalState) (F G : Reading) : ℝ :=
  ∫ σ, F σ * G σ ∂ν.val.toMeasure

variable {F H G : Reading} {S T : Finset Site} {r : ℕ} {o : Site}

theorem pull_local (h : SpinLocal (translate o (box r)) F) (i : Fin 3) :
    SpinLocal (translate o (box r)) (pull o i F) := by
  intro σ τ e
  apply h
  intro x hx
  refine e _ (mem_translate.mpr ?_)
  rw [siteReflection, add_sub_cancel_right]
  exact (reflectSite_mem_box_iff i r _).mpr (mem_translate.mp hx)

theorem pull_even (h : EvenSpin F) (o : Site) (i : Fin 3) : EvenSpin (pull o i F) :=
  fun σ => h (σ ∘ siteReflection o i)

theorem pull_diff_odd (F : Reading) (o : Site) (i : Fin 3) (σ : SpinConfiguration) :
    F (σ ∘ siteReflection o i) - pull o i F (σ ∘ siteReflection o i) =
      -(F σ - pull o i F σ) := by
  have ht : (σ ∘ siteReflection o i) ∘ siteReflection o i = σ := by
    funext x
    change σ (reflectSite i ((reflectSite i (x-o) + o)-o) + o) = σ x
    rw [add_sub_cancel_right, show reflectSite i (reflectSite i (x-o)) = x-o from
      (reflectSite i).left_inv _, sub_add_cancel]
  simp only [pull, ht, neg_sub]

theorem pull_three (h : InversionOdd o F) :
    pull o 2 (pull o 1 (pull o 0 F)) = -F := by
  funext σ
  refine Eq.trans ?_ (h σ)
  apply congrArg F
  funext i
  simp only [Function.comp_apply, siteReflection, add_sub_cancel_right]
  apply congrArg σ
  ext d
  fin_cases d <;> simp [reflectSite_apply] <;> ring

theorem pull_integral (ν : CriticalState) (h : SpinLocal (translate o (box r)) F)
    (i : Fin 3) :
    (∫ σ, pull o i F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  have hd : SpinLocal (translate o (box r)) (fun σ => F σ - pull o i F σ) :=
    fun σ τ e => congrArg₂ (· - ·) (h σ τ e) (pull_local h i σ τ e)
  have he := hd.integral_mirror_odd ν (o := o) (i := i) (pull_diff_odd F o i)
  rw [integral_sub (h.integrable ν.val) ((pull_local h i).integrable ν.val)] at he
  exact (sub_eq_zero.mp he).symm

theorem pull_size (ν : CriticalState) (h : SpinLocal (translate o (box r)) F)
    (i : Fin 3) : size ν (pull o i F) = size ν F :=
  pull_integral ν h.abs i

theorem pairing_sub (ν : CriticalState) (hf : SpinLocal S F) (hh : SpinLocal S H)
    (hg : SpinLocal T G) :
    pairing ν (F-H) G = pairing ν F G - pairing ν H G := by
  simp only [pairing, Pi.sub_apply, sub_mul]
  exact integral_sub ((hf.product hg).integrable ν.val) ((hh.product hg).integrable ν.val)

theorem size_sub (ν : CriticalState) (hf : SpinLocal S F) (hh : SpinLocal S H) :
    size ν (F-H) ≤ size ν F + size ν H := by
  have h : SpinLocal S (F-H) :=
    fun σ τ e => congrArg₂ (· - ·) (hf σ τ e) (hh σ τ e)
  unfold size
  rw [← integral_add (hf.abs.integrable ν.val) (hh.abs.integrable ν.val)]
  exact integral_mono (h.abs.integrable ν.val)
    ((hf.abs.integrable ν.val).add (hh.abs.integrable ν.val)) (fun σ => abs_sub _ _)

/-- One coordinate-odd estimate costs a factor three for central inversion.
No generally false cancellation against an arbitrary exterior test is used. -/
theorem inversion_estimate (ν : CriticalState) {C : ℝ} (hC : 0 ≤ C)
    (hf : SpinLocal (translate o (box r)) F) (hg : SpinLocal T G)
    (he : EvenSpin F) (ho : InversionOdd o F)
    (mirror : ∀ i : Fin 3, ∀ U : Reading, SpinLocal (translate o (box r)) U →
      (∀ σ, U (σ ∘ siteReflection o i) = -U σ) → EvenSpin U →
      |pairing ν U G| ≤ C * size ν U * size ν G) :
    |pairing ν F G| ≤ 3 * C * size ν F * size ν G := by
  have step (i : Fin 3) (H : Reading) (hl : SpinLocal (translate o (box r)) H)
      (he' : EvenSpin H) (hs : size ν H = size ν F) :
      |pairing ν H G - pairing ν (pull o i H) G| ≤ 2 * (C * size ν F * size ν G) := by
    have hp := pull_local hl i
    have hd : SpinLocal (translate o (box r)) (H - pull o i H) :=
      fun σ τ e => congrArg₂ (· - ·) (hl σ τ e) (hp σ τ e)
    have he'' : EvenSpin (H - pull o i H) := fun σ => congrArg₂ (· - ·) (he' σ)
      (pull_even he' o i σ)
    rw [← pairing_sub ν hl hp hg]
    apply (mirror i _ hd (pull_diff_odd H o i) he'').trans
    have hs' := size_sub ν hl hp
    rw [pull_size ν hl, hs] at hs'
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hC)
      (size_nonneg ν G)).trans_eq (by ring)
  have h₀ := step 0 F hf he rfl
  have h₁ := step 1 _ (pull_local hf 0) (pull_even he o 0) (pull_size ν hf 0)
  have h₂ := step 2 _ (pull_local (pull_local hf 0) 1) (pull_even (pull_even he o 0) o 1)
    ((pull_size ν (pull_local hf 0) 1).trans (pull_size ν hf 0))
  have hn : pairing ν (-F) G = -pairing ν F G := by
    simp only [pairing, Pi.neg_apply, neg_mul, integral_neg]
  rw [pull_three ho, hn] at h₂
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

end StressTensor.Affine.Exchange
end
