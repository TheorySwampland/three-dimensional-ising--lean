module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionGap
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only loss beyond the transport bound is the concentration
of negative projected currents. A uniform reference radius is used
for all packets, irrespective of the total variation of the curve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Real Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {n N : ℕ} {R : ℝ} {p : ℕ → E}
    {J : Fin (n+1) → E} {w : ι → Fin (n+1) → ℝ}

def projectionMass (p : ℕ → E) (J : Fin (n+1) → E) (w : ι → Fin (n+1) → ℝ)
    (j : ι) : ℝ := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (w j)

def packetLoss (p : ℕ → E) (J : Fin (n+1) → E) (w : ι → Fin (n+1) → ℝ) :=
  let m := projectionMass p J w
  ∑ i ∈ range n, projectionLoss (p (i+1)-p i) (fun j => flow Fin.val J (w j) i)
    (fun j => m j / ∑ t, m t)

variable {l : ℕ → ℝ}

theorem projection_price
    (hr : 0 < R) (hp : ∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ R)
    (hq : ∀ k < n, ∑ j, flow Fin.val J (w j) k = l k • (p (k+1)-p k))
    (hl : ∀ k, 0 ≤ l k)
    (hnet : ∀ j, net J (w j) = 0) (hw : ∀ j, size (w j) ≤ N) :
    -(N+2:ℝ)*(∑ j, projectionMass p J w j) - packetLoss p J w ≤
      ∑ j, charge p J (w j) (fun q => log (R/‖chord p q‖)) := by
  let Q (i : ℕ) (j : ι) := flow Fin.val J (w j) i
  let d (i : ℕ) := p (i+1)-p i
  let m := projectionMass p J w
  let M := ∑ j, m j
  let c := fun j => m j/M
  let r := fun i j => ⟪Q i j,d i⟫ * max (log (R * ‖Q i j‖ / m j)) 0
  have hm (j) : 0 ≤ m j := by
    unfold m projectionMass cost
    exact sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hM : 0 ≤ M := sum_nonneg fun j _ => hm j
  have hc (j) : 0 ≤ c j := div_nonneg (hm j) hM
  have hi (i) (hi : i ∈ range n) :
      -2 * (∑ j, ‖d i‖ * ‖Q i j‖) - projectionLoss (d i) (Q i) c ≤ ∑ j, r i j := by
    have hz (j) : ‖d i‖ * ‖Q i j‖ ≤ m j :=
      single_le_sum (f := fun k => ‖d k‖ * ‖Q k j‖)
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi
    rcases hM.eq_or_lt with h|h
    · have he (j) : m j = 0 := le_antisymm
        ((single_le_sum (f := m) (fun j _ => hm j) (mem_univ j)).trans h.ge) (hm j)
      have h₁ (j) : ‖d i‖ * ‖Q i j‖ = 0 :=
        le_antisymm ((hz j).trans (he j).le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h₂ (j) : ⟪Q i j,d i⟫ = 0 := abs_nonpos_iff.mp
        ((abs_real_inner_le_norm _ _).trans (by rw [mul_comm,h₁]))
      simp [r,projectionLoss,log_loss,h₁,h₂]
    have hs : (∑ j, c j) = 1 := by
      rw [show c = fun j => m j/M from rfl,←sum_div]
      exact div_self h.ne'
    have h₀ (j) : c j*M = m j := div_mul_cancel₀ _ h.ne'
    have hk (j) (hj : c j = 0) : ‖d i‖ * ‖Q i j‖ = 0 :=
      le_antisymm ((hz j).trans (by rw [←h₀,hj,zero_mul]))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have ht := projection_high (q := Q i) (d := d i)
      (hq i (mem_range.mp hi)) (hl i) hc hs hk h hr
    simpa only [h₀,r] using ht
  have hh := sum_le_sum hi
  rw [sum_sub_distrib,←mul_sum,sum_comm (s := range n) (t := univ),
    sum_comm (s := range n) (t := univ)] at hh
  change -2 * M - packetLoss p J w ≤ ∑ j, ∑ i ∈ range n, r i j at hh
  have hb := sum_le_sum (s := univ) fun j _ => clip_packet (hnet j) (hw j) hr hp
  rw [sum_sub_distrib,←mul_sum] at hb
  change (∑ j, ∑ i ∈ range n, r i j) - N*M ≤ _ at hb
  change -(N+2:ℝ)*M - _ ≤ _
  linarith only [hh,hb]

theorem current_projection_price [FiniteDimensional ℝ E]
    (F : E → ℝ) (b a : ℕ → ℝ)
    (hr : 0 < R) (hp : ∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ R)
    (hl : ∀ k, 0 ≤ l k) (hs : ∀ i, ∑ j, w j i = 1)
    (hnet : ∀ j, net (fun i : Fin (n+1) => current F p l b a i) (w j) = 0)
    (hw : ∀ j, size (w j) ≤ N) :
    let V := fun i : Fin (n+1) => current F p l b a i;
    -(N+2:ℝ)*(∑ j, projectionMass p V w j) - packetLoss p V w ≤
      ∑ j, charge p V (w j) (fun q => log (R/‖chord p q‖)) := by
  intro V
  refine projection_price hr hp ?_ hl hnet hw
  intro i hi
  rw [←flow_sum,show (∑ j, w j) = 1 from funext fun k => by rw [Finset.sum_apply,hs]; rfl]
  exact (flow_path _ hi.le).trans (current_sum F p l b a i)

end UniqueCFT.Rigidity.Velocity.Circuit
end
