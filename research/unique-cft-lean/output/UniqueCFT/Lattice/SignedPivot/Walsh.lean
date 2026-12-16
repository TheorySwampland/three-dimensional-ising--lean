module

public import UniqueCFT.Lattice.SignedPivot.Weight
public import UniqueCFT.Lattice.SignedPivot.Current
public import UniqueCFT.Lattice.Mixing.Bounded
import Mathlib.Tactic.Ring

/-! Expand a fixed four-terminal assignment in the six two-point
functions and one even four-point function of the contracted graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent IsingI.Harnack Fusion Mixing

open scoped Classical
open DSS (sgn)

def signs (s t u : Bool) : Terminal → Bool :=
  fun k => if k.1 then (if k.2 then true else s) else if k.2 then t else u

variable {V E : Type}

private lemma eq_signs (a c b d : V) (σ : V → Bool) (s t u : Bool) :
    marks a c b d σ = signs s t u ↔
      σ a = true ∧ σ c = s ∧ σ b = t ∧ σ d = u := by
  constructor
  · intro h
    exact ⟨congrFun h (true,true), congrFun h (true,false), congrFun h (false,true),
      congrFun h (false,false)⟩
  rintro ⟨ha,hc,hb,hd⟩
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> assumption

private lemma mask_and (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) =
      (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) := by
  by_cases h : P <;> simp [h]

private lemma mask_bool (x y : Bool) :
    (if x = y then (1 : ℝ) else 0) = (1 + sgn y * sgn x) / 2 := by
  cases x <;> cases y <;> norm_num [sgn]

private lemma expansion (a c b d : V) (σ : V → Bool) (s t u : Bool) :
    8 * ((if marks a c b d σ = signs s t u then (1 : ℝ) else 0) +
      (if marks a c b d (fun i => !σ i) = signs s t u then (1 : ℝ) else 0)) =
    1 + sgn s * (sgn (σ a) * sgn (σ c)) + sgn t * (sgn (σ a) * sgn (σ b)) +
      sgn u * (sgn (σ a) * sgn (σ d)) + (sgn s * sgn t) * (sgn (σ c) * sgn (σ b)) +
      (sgn s * sgn u) * (sgn (σ c) * sgn (σ d)) +
      (sgn t * sgn u) * (sgn (σ b) * sgn (σ d)) +
      (sgn s * sgn t * sgn u) *
        ((sgn (σ a) * sgn (σ c)) * (sgn (σ b) * sgn (σ d))) := by
  simp only [eq_signs, mask_and, mask_bool, DSS.sgn_neg, show sgn true = 1 from rfl]
  ring

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem flip (J : V → V → ℝ) (F : (V → Bool) → ℝ) :
    DSS.average J 0 (fun σ => F (fun x => !σ x)) = DSS.average J 0 F := by
  have hm (σ : V → Bool) : DSS.mass J 0 (fun x => !σ x) = DSS.mass J 0 σ := by
    simpa only [neg_zero] using DSS.mass_flip J 0 σ
  rw [DSS.average, DSS.average, ← DSS.flipEquiv.sum_comp]
  simp only [DSS.flipEquiv, Equiv.coe_fn_mk, hm, Bool.not_not]

variable [Fintype E] [DecidableEq E] (g : Graph V E)

/-- Each positive terminal is placed first. The other three spins
are arbitrary. The fourth moment has the inner and outer pair order. -/
theorem atom_formula (a c b d : V) (s t u : Bool) :
    16 * atom (coupling g) a c b d (signs s t u) =
    1 + sgn s * g.corr Finset.univ a c + sgn t * g.corr Finset.univ a b +
      sgn u * g.corr Finset.univ a d + (sgn s * sgn t) * g.corr Finset.univ c b +
      (sgn s * sgn u) * g.corr Finset.univ c d +
      (sgn t * sgn u) * g.corr Finset.univ b d +
      (sgn s * sgn t * sgn u) * four g a c b d := by
  let J := coupling g
  let F (σ : V → Bool) := if marks a c b d σ = signs s t u then (1 : ℝ) else 0
  have hs : 16 * atom J a c b d (signs s t u) =
      DSS.average J 0 (fun σ => 8 * (F σ + F (fun i => !σ i))) := by
    rw [average_mul_scalar, DSS.average_add, flip J F]
    change 16 * DSS.average J 0 F = _
    ring
  rw [hs]
  unfold F J
  simp only [expansion, DSS.average_add, DSS.average_const, average_mul_scalar, four_average,
    ← correlation_eq, DSS.correlation]

end UniqueCFT.SignedPivot
end
