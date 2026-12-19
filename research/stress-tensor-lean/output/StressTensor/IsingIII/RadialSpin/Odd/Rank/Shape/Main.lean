module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Shape.Column
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
import Mathlib.GroupTheory.Perm.Fin

/-! Symmetry and trace constraints on the free indices of tensor fluxes.
The linear weight has one distinguished coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ} {E : Type*} {T : Index (n+1) → E}

theorem Symmetric.lower (h : Symmetric T) : lowerSymmetric T := by
  intro a v σ
  let τ := Equiv.Perm.decomposeFin.symm (0, σ)
  have he : (Fin.cons a v : Index (n+1)) ∘ τ = Fin.cons a (v ∘ σ) := by
    funext i
    cases i using Fin.cases <;> simp [τ]
  exact (congrArg T he.symm).trans (h _ τ)

theorem Tracefree.lower [AddCommMonoid E] (h : Tracefree T) : lowerTracefree T := by
  intro a v k l hkl
  simpa only [← Fin.cons_update] using
    h (Fin.cons a v) k.succ l.succ (mt Fin.succ_inj.mp hkl)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {χ : RealTest} {w : Point 2 → ℝ}

theorem column_symmetric {J : Index (n+1) → Space μ} (h : lowerSymmetric J)
    (d s : ℝ) (χ : RealTest) (F G : Ambient μ) (w : Point 2 → ℝ) :
    Symmetric (fun v : Index n => column hμ hs d (fun i => J (Fin.cons i v)) s χ F G w) := by
  intro v σ
  exact congrArg (fun T => column hμ hs d T s χ F G w) (funext fun i => h i v σ)

theorem column_tracefree {J : Index (n+1) → Space μ} (ht : lowerTracefree J)
    (hm : ∀ v, Mode hs d (J v)) (s : ℝ) (hχ : HasCompactSupport ⇑χ)
    (F G : Ambient μ) (hw : Continuous w) :
    Tracefree (fun v : Index n => column hμ hs d (fun i => J (Fin.cons i v)) s χ F G w) := by
  intro v k l hkl
  let B := fun a i : Fin 3 => J (Fin.cons i (Function.update (Function.update v k a) l a))
  have hB (a i : Fin 3) : Mode hs d (B a i) := hm _
  have hz (i : Fin 3) : (∑ a, B a i) = 0 := ht i v k l hkl
  have he := column_sum hμ hs hB s hχ F G hw (fun _ => 1)
  simp only [one_smul, one_mul, hz, column_zero] at he
  exact he.symm

variable {J : Index (n+2) → Space μ}

theorem constantFlux_symmetric (hsym : Symmetric J) (_hm : ∀ v, Mode hs d (J v))
    (s : ℝ) (_hχ : Cutoff χ) (u : Space μ) (G : Ambient μ) :
    Symmetric (constantFlux hμ hs d J s χ u G) := by
  rw [funext (constantFlux_column hμ hs d J s χ u G)]
  exact column_symmetric hμ hs hsym.lower _ _ _ _ _ _

theorem constantFlux_tracefree (ht : Tracefree J) (hm : ∀ v, Mode hs d (J v))
    (s : ℝ) (hχ : Cutoff χ) (u : Space μ) (G : Ambient μ) :
    Tracefree (constantFlux hμ hs d J s χ u G) := by
  rw [funext (constantFlux_column hμ hs d J s χ u G)]
  exact column_tracefree hμ hs ht.lower hm s hχ.compact _ _ continuous_const

theorem linearFlux_symmetric (hsym : Symmetric J) (_hm : ∀ v, Mode hs d (J v))
    (s : ℝ) (_hχ : Cutoff χ) (u : Space μ) (G : Ambient μ) :
    lowerSymmetric (linearFlux hμ hs d J s χ u G) := by
  intro b
  simp only [linearFlux_column]
  exact column_symmetric hμ hs hsym.lower _ _ _ _ _ _

theorem linearFlux_tracefree (ht : Tracefree J) (hm : ∀ v, Mode hs d (J v))
    (s : ℝ) (hχ : Cutoff χ) (u : Space μ) (G : Ambient μ) :
    lowerTracefree (linearFlux hμ hs d J s χ u G) := by
  intro b
  simp only [linearFlux_column]
  exact column_tracefree hμ hs ht.lower hm s hχ.compact _ _ (continuous_apply b)

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
