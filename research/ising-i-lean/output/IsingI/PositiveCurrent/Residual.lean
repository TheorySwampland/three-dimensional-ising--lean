module

public import IsingI.PositiveCurrent.Taylor

/-! The random zero-field remainder. Write the doubled one-replica
partition function as the subset convolution of the marked part with
the zero-field partition function. The derivative of the marked part
can only involve smaller domains, proving its positivity by induction. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

omit [DecidableEq E] in
theorem repMoment_empty (f : V → ℝ) (h : ℝ) :
    g.repMoment f h 0 ∅ = 1 := by
  have he : g.edges ∅ = ∅ := by ext; simp
  simp [repMoment, spinAvg, fieldWeight, fieldY, he]

omit [DecidableEq E] in
theorem repMoment_zero_pos (f : V → ℝ) (h : ℝ) (D : Finset V) :
    0 < g.repMoment f h 0 D := by
  apply div_pos _ (by positivity)
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro σ _
  rw [pow_zero, mul_one]
  exact Real.exp_pos _

omit [DecidableEq E] in
theorem repMass_pos (f : V → ℝ) (h : ℝ) (D : Finset V) :
    0 < g.repMass f h D := by
  apply Finset.sum_pos _ (Finset.powerset_nonempty D)
  exact fun S _ => mul_pos (g.repMoment_zero_pos f h S) (g.repMoment_zero_pos f 0 _)

/-- Marked components exhaust a random subdomain. The complement carries
two unmarked replicas and hence has the original zero-field law. -/
theorem exists_marked_weight (f : V → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hc : g.ComponentIdentity f) (h : ℝ) (hh : 0 ≤ h) :
    ∃ W : Finset V → ℝ, 0 ≤ W ∧
      conv (g.repMoment f 0 0) W = g.repMoment f h 0 := by
  obtain ⟨Q, hQ⟩ := conv_solve convUnit _ (g.repMoment_empty f 0)
  let W (t : ℝ) := conv (g.repMoment f t 0) Q
  have hz : W 0 = convUnit := by
    dsimp only [W]
    rw [conv_comm, hQ]
  have hd (D : Finset V) (t : ℝ) :
      HasDerivAt (fun z => W z D) (2 * conv (g.connMoment f t 1) (W t) D) t := by
    have ht := conv_deriv_left (fun z => g.repMoment f z 0) (g.repMoment f t 1)
      Q t (fun S => g.repMoment_deriv f 0 S t) D
    rw [hc.first, conv_assoc] at ht
    exact ht
  have hp (D : Finset V) : ∀ t, 0 ≤ t → 0 ≤ W t D := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      apply nonneg_of_deriv_on_ray (fun t => W t D)
        (fun t => 2 * conv (g.connMoment f t 1) (W t) D) (hd D)
      · rw [hz, convUnit]
        split <;> norm_num
      · intro t ht
        apply mul_nonneg (by norm_num)
        apply Finset.sum_nonneg
        intro S hS
        rcases S.eq_empty_or_nonempty with rfl | hne
        · rw [g.connMoment_empty f t 0, zero_mul]
        · exact mul_nonneg (g.connMoment_nonneg f t hf ht 1 S)
            (ih _ (Finset.sdiff_ssubset (Finset.mem_powerset.mp hS) hne) t ht)
  refine ⟨W h, fun D => hp D h hh, ?_⟩
  unfold W
  rw [conv_comm, conv_assoc, hQ, conv_unit_right]

omit [DecidableEq E] in
theorem repMass_split (f : V → ℝ) (h : ℝ) {W : Finset V → ℝ}
    (hs : conv (g.repMoment f 0 0) W = g.repMoment f h 0) :
    conv (g.repMass f 0) W = g.repMass f h := by
  unfold repMass
  rw [conv_assoc, hs, conv_comm]

def residualWeight (g : Graph V E) (f : V → ℝ) (h : ℝ) (W : Finset V → ℝ)
    (D : Finset V) : ℝ :=
  g.repMass f 0 D * W (Finset.univ \ D) / g.repMass f h Finset.univ

omit [DecidableEq E] in
theorem residualWeight_nonneg (f : V → ℝ) (h : ℝ) {W : Finset V → ℝ}
    (hw : 0 ≤ W) (D : Finset V) : 0 ≤ g.residualWeight f h W D :=
  div_nonneg (mul_nonneg (g.repMass_pos f 0 D).le (hw _)) (g.repMass_pos f h _).le

omit [DecidableEq E] in
theorem residualWeight_sum (f : V → ℝ) (h : ℝ) {W : Finset V → ℝ}
    (hs : conv (g.repMoment f 0 0) W = g.repMoment f h 0) :
    ∑ D, g.residualWeight f h W D = 1 := by
  have he := congrFun (g.repMass_split f h hs) Finset.univ
  simp only [conv, Finset.powerset_univ] at he
  simp only [residualWeight, div_eq_mul_inv, ← Finset.sum_mul, he, mul_inv_cancel₀ (g.repMass_pos f h _).ne']

omit [DecidableEq E] in
theorem residualWeight_sum_mul (f : V → ℝ) (h : ℝ) (W F : Finset V → ℝ) :
    g.repMass f h Finset.univ * (∑ D, g.residualWeight f h W D * F D) =
      conv (fun D => g.repMass f 0 D * F D) W Finset.univ := by
  rw [conv, Finset.powerset_univ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [residualWeight, ← mul_assoc, mul_div_cancel₀ _ (g.repMass_pos f h _).ne']
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
