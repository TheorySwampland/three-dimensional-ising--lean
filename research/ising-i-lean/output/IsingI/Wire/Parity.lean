module

public import IsingI.Wire.Parity.Limit
public import IsingI.WireBound.Field

/-! Removing the finite-strength parameter from a two-wire upper bound. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent Grid BoxHit Filter
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The even sector contains the vacuum term. -/
theorem sector_zero_pos (g : Graph V E) (D W U : Finset V) :
    0 < sector (g.Z D) W U 0 := by
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => g.Z_nonneg _ _)
    ⟨∅, by simp, ?_⟩
  refine Finset.sum_pos' (fun _ _ => g.Z_nonneg _ _) ⟨∅, by simp, ?_⟩
  simpa using g.Z_pos D

private theorem ratio_limit {s P M : ℝ → ℝ} {a b d : ℝ}
    (hs : ∀ t, 0 < s t) (ha : 0 < a) (hd : 0 < d)
    (hP : Tendsto (fun t => s t * P t) atTop (𝓝 (d * (a + b))))
    (hM : Tendsto (fun t => s t * M t) atTop (𝓝 (d * (a - b)))) :
    Tendsto (fun t => (P t - M t) / (P t + M t)) atTop (𝓝 (b / a)) := by
  have hn := hP.sub hM
  have he := hP.add hM
  rw [show d * (a + b) - d * (a - b) = 2 * d * b by ring] at hn
  rw [show d * (a + b) + d * (a - b) = 2 * d * a by ring] at he
  have h := hn.div he (by positivity)
  rw [mul_div_mul_left _ _ (by positivity)] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp only [Pi.div_apply, ← mul_sub, ← mul_add, mul_div_mul_left _ _ (hs t).ne']

/-- For arbitrary finite volumes, the two-field excess tends to the ratio
of the odd-odd and even-even current sums. -/
theorem tendsto_parity (g : Graph V E) (D W U : Finset V) :
    Tendsto (fun t : ℝ =>
      (DSS.part (ordinaryCoupling g D) (ordinaryField t W + ordinaryField t U) -
       DSS.part (ordinaryCoupling g D) (ordinaryField t W - ordinaryField t U)) /
      (DSS.part (ordinaryCoupling g D) (ordinaryField t W + ordinaryField t U) +
       DSS.part (ordinaryCoupling g D) (ordinaryField t W - ordinaryField t U))) atTop
      (𝓝 (sector (g.Z D) W U 1 / sector (g.Z D) W U 0)) := by
  refine ratio_limit (s := scale W U) (d := (2 : ℝ)^Fintype.card V)
    (fun t => by unfold scale; positivity) (sector_zero_pos g D W U) (by positivity) ?_ ?_
  · simpa only [one_smul, one_mul] using tendsto_scaledPart g D W U 1 (Or.inl rfl)
  · simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using
      tendsto_scaledPart g D W U (-1) (Or.inr rfl)

/-- No inclusion of either box in the graph is needed. Each field is
supported just on the available sites. -/
theorem tendsto_wire (T : Finset Site) (o p : Site) (r : ℕ) :
    Tendsto (fun t => WireBound.wire t T o p r) atTop
      (𝓝 (sector ((graph T).Z Finset.univ) (inside T (translate o (box r)))
        (inside T (translate p (box r))) 1 /
        sector ((graph T).Z Finset.univ) (inside T (translate o (box r)))
          (inside T (translate p (box r))) 0)) := by
  have he : (graph T).edges Finset.univ = Finset.univ := by ext; simp
  have hJ : ordinaryCoupling (graph T) Finset.univ = Harnack.coupling (graph T) := by
    funext i j
    simp only [ordinaryCoupling, Harnack.coupling, he]
  have hf (t : ℝ) (x : Site) :
      ordinaryField t (inside T (translate x (box r))) = WireBound.boxField t T x r := by
    funext i
    simp only [ordinaryField, WireBound.boxField, mem_inside]
  simpa only [WireBound.wire, hJ, hf] using
    tendsto_parity (graph T) Finset.univ (inside T (translate o (box r)))
      (inside T (translate p (box r)))

/-- A uniform two-field bound transfers to the two parity sectors. -/
theorem parity_le (T : Finset Site) (o p : Site) (r : ℕ) {C : ℝ}
    (hc : ∀ t : ℝ, 0 ≤ t → WireBound.wire t T o p r ≤ C) :
    (∑ P ∈ subs (inside T (translate o (box r))) 1,
      ∑ Q ∈ subs (inside T (translate p (box r))) 1, (graph T).Z Finset.univ (src P + src Q)) ≤
    (∑ P ∈ subs (inside T (translate o (box r))) 0,
      ∑ Q ∈ subs (inside T (translate p (box r))) 0, (graph T).Z Finset.univ (src P + src Q)) * C := by
  have h := le_of_tendsto (tendsto_wire T o p r) ((eventually_ge_atTop 0).mono hc)
  rw [mul_comm]
  exact (div_le_iff₀ (sector_zero_pos _ _ _ _)).mp h

end IsingI.Wire
end
