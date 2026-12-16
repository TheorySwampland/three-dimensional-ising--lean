module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Reconstructing a rapidly decreasing jet in real momentum coordinates

Evaluation on the finitely many coordinate tuples has a continuous
complex-linear left inverse. This gives uniform bounds and holomorphy
in the extra complex parameter by the same reduction to scalar entries.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open scoped ContDiff

abbrev Flat (m : ℕ) := Fin m → ℝ

variable {m n : ℕ}

def partialAt (i : Fin m) (g : Flat m → ℂ) (p : Flat m) :=
  fderiv ℝ g p (Pi.single i 1)

abbrev Jet (m n : ℕ) := Flat m [×n]→L[ℝ] ℂ

def coordinates (m n : ℕ) : Jet m n →ₗ[ℂ] ((Fin n → Fin m) → ℂ) where
  toFun f v := f (fun i => Pi.single (v i) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_injective (m n : ℕ) : Function.Injective (coordinates m n) := by
  intro f g h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℝ (Fin m))
  intro v
  simp only [Pi.basisFun_apply]
  exact congrFun h v

theorem coordinates_inverse (m n : ℕ) :
    ∃ L : ((Fin n → Fin m) → ℂ) →L[ℂ] Jet m n, ∀ f, L (coordinates m n f) = f := by
  obtain ⟨l, hl⟩ := (coordinates m n).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coordinates_injective m n))
  exact ⟨l.toContinuousLinearMap, fun x => DFunLike.congr_fun hl x⟩

theorem entry_succ {g : Flat m → ℂ} (hg : ContDiff ℝ ∞ g) (x : Flat m)
    (v : Fin (n+1) → Fin m) :
    coordinates m (n+1) (iteratedFDeriv ℝ (n+1) g x) v =
    coordinates m n (iteratedFDeriv ℝ n (partialAt (v (Fin.last n)) g) x) (Fin.init v) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  change iteratedFDeriv ℝ (n+1) g x (fun i => Pi.single (v i) 1) =
    iteratedFDeriv ℝ n (fun y => fderiv ℝ g y (Pi.single (v (Fin.last n)) 1)) x
      (fun i => Pi.single (Fin.init v i) 1)
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  rfl

variable {P : (ℂ → Flat m → ℂ) → Prop} {D : Set ℂ}
    (hs : ∀ F, P F → ∀ z : ℂ, ContDiff ℝ ∞ (F z))
    (hd : ∀ F, P F → ∀ i, P (fun z => partialAt i (F z)))

include hs hd in
theorem entry_closed {F : ℂ → Flat m → ℂ} (hf : P F) (v : Fin n → Fin m) :
    P (fun z p => coordinates m n (iteratedFDeriv ℝ n (F z) p) v) := by
  induction n generalizing F with
  | zero =>
    have he (z : ℂ) (p : Flat m) : coordinates m 0 (iteratedFDeriv ℝ 0 (F z) p) v = F z p :=
      by
        change iteratedFDeriv ℝ 0 (F z) p (fun i => Pi.single (v i) 1) = F z p
        rw [iteratedFDeriv_zero_apply]
    simp only [he]
    exact hf
  | succ n ih =>
    simp only [entry_succ (hs F hf _)]
    exact ih (hd _ hf _) _

include hs hd in
theorem iterated_decay
    (hr : ∀ F, P F → ∀ k : ℕ, ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖^k * ‖F z p‖ ≤ C)
    {F} (hf : P F) (k n : ℕ) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖^k * ‖iteratedFDeriv ℝ n (F z) p‖ ≤ C := by
  obtain ⟨L, hL⟩ := coordinates_inverse m n
  choose C hC using fun v : Fin n → Fin m => hr _ (entry_closed hs hd hf v) k
  refine ⟨‖L‖ * (∑ v, |C v|), fun z hz p => ?_⟩
  let u := coordinates m n (iteratedFDeriv ℝ n (F z) p)
  have hu : ‖(‖p‖^k : ℝ) • u‖ ≤ ∑ v, |C v| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ v, |C v|)).mpr
    intro v
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (hC v z hz p).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun w => |C w|) (fun w _ => abs_nonneg _) (Finset.mem_univ v)))
  calc
    _ = ‖p‖^k * ‖L u‖ := by rw [show L u = _ from hL _]
    _ ≤ ‖p‖^k * (‖L‖ * ‖u‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm, ← Real.norm_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ k), ← norm_smul]
      exact mul_le_mul_of_nonneg_left hu (norm_nonneg L)

include hs hd in
theorem iterated_hol (hhol : ∀ F, P F → ∀ p, Differentiable ℂ (fun z => F z p))
    {F} (hf : P F) (n : ℕ) (p : Flat m) :
    Differentiable ℂ (fun z => iteratedFDeriv ℝ n (F z) p) := by
  obtain ⟨L, hL⟩ := coordinates_inverse m n
  have hh : Differentiable ℂ (fun z => coordinates m n (iteratedFDeriv ℝ n (F z) p)) :=
    differentiable_pi.mpr fun v => hhol _ (entry_closed hs hd hf v) p
  simpa only [Function.comp_def, hL] using L.differentiable.comp hh

theorem partial_bound {g : Flat m → ℝ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n g p‖ ≤ C) (i : Fin m) (n : ℕ) :
    ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ g x (Pi.single i 1)) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb (n+1)
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine ⟨‖(Pi.single i 1 : Flat m)‖ * C, fun p => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (hd.contDiffAt) (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)

end UniqueCFT.Modular.Bisognano
end
