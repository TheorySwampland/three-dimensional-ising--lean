module

public import UniqueCFT.Lattice.Mixing.Replica
public import UniqueCFT.Lattice.Mixing.Flip

/-!
# Disagreement bonds conditioned on two spin configurations

An observable of the open disagreement edges is averaged against its
Edwards–Sokal kernel. This kernel uses only the spins and couplings, so
adding a common external field leaves the observable itself unchanged.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Sites at which the two spin configurations disagree. -/
def dissent (σ τ : V → Bool) : Finset V := Finset.univ.filter (fun v => σ v ≠ τ v)

omit [DecidableEq V] in
@[simp] theorem mem_dissent (σ τ : V → Bool) (v : V) :
    v ∈ dissent σ τ ↔ σ v ≠ τ v := by simp [dissent]

/-- The bond law conditional on a spin configuration, on subsets of
the edges induced by D. -/
def bondKernel (D : Finset V) (σ : V → Bool) (B : Finset E) : ℝ :=
  (if fkAligned g B σ then fkBond g D B else 0) / weight g D σ

/-- Expectation under the conditional bond law. -/
def bondTest (D : Finset V) (F : Finset E → ℝ) (σ : V → Bool) : ℝ :=
  ∑ B ∈ (g.edges D).powerset, bondKernel g D σ B * F B

/-- The FK sample on disagreement sites has doubled couplings. -/
def clusterTest (F : Finset E → ℝ) (σ τ : V → Bool) : ℝ :=
  bondTest (doubled g) (dissent σ τ) F σ

/-- Indicator that the component of a single terminal meets a window. -/
def reaches (x : V) (J : Finset V) (B : Finset E) : ℝ :=
  if fkConnects g {x} J B then 1 else 0

/-- Number of sites in a receiver set reached by the terminal cluster. -/
def count (x : V) (I : Finset V) (B : Finset E) : ℝ :=
  ∑ i ∈ I, reaches g x {i} B

/-- Conditional hit probability used for the erasure comparison. -/
def hit (x : V) (J : Finset V) : (V → Bool) → (V → Bool) → ℝ :=
  clusterTest g (reaches g x J)

/-- Conditional mean of the number of reached sites, in units of v. -/
def volume (x : V) (I : Finset V) (v : ℝ) (σ τ : V → Bool) : ℝ :=
  clusterTest g (count g x I) σ τ / v

omit [Fintype V] in
theorem bondKernel_nonneg (D : Finset V) (σ : V → Bool) (B : Finset E) :
    0 ≤ bondKernel g D σ B := by
  apply div_nonneg _ (Real.exp_pos _).le
  split
  · exact fkBond_nonneg g D B
  · exact le_rfl

omit [Fintype V] in
theorem bondKernel_sum (D : Finset V) (σ : V → Bool) :
    ∑ B ∈ (g.edges D).powerset, bondKernel g D σ B = 1 := by
  unfold bondKernel
  rw [← Finset.sum_div, ← fieldWeight_eq_sum_fkBond, ← weight_eq]
  exact div_self (Real.exp_pos _).ne'

omit [Fintype V] in
theorem bondTest_nonneg (D : Finset V) {F : Finset E → ℝ}
    (h : ∀ B, 0 ≤ F B) (σ : V → Bool) : 0 ≤ bondTest g D F σ :=
  Finset.sum_nonneg fun B _ => mul_nonneg (bondKernel_nonneg g D σ B) (h B)

omit [Fintype V] in
theorem bondTest_le_one (D : Finset V) {F : Finset E → ℝ}
    (h : ∀ B, F B ≤ 1) (σ : V → Bool) : bondTest g D F σ ≤ 1 :=
  (Finset.sum_le_sum fun B _ => mul_le_of_le_one_right
    (bondKernel_nonneg g D σ B) (h B)).trans_eq (bondKernel_sum g D σ)

omit [Fintype V] [DecidableEq E] in
theorem reaches_nonneg (x : V) (J : Finset V) (B : Finset E) :
    0 ≤ reaches g x J B := by unfold reaches; split <;> norm_num

omit [Fintype V] [DecidableEq E] in
theorem reaches_singleton (x i : V) (B : Finset E) :
    reaches g x {i} B = if g.Linked B x i then 1 else 0 := by
  simp [reaches, fkConnects]

theorem hit_nonneg (x : V) (J : Finset V) (σ τ : V → Bool) :
    0 ≤ hit g x J σ τ :=
  bondTest_nonneg _ _ (reaches_nonneg g x J) _

theorem hit_le_one (x : V) (J : Finset V) (σ τ : V → Bool) :
    hit g x J σ τ ≤ 1 :=
  bondTest_le_one _ _ (F := reaches g x J) (fun B => by unfold reaches; split <;> norm_num) _

theorem volume_eq (x : V) (I : Finset V) (v : ℝ) (σ τ : V → Bool) :
    volume g x I v σ τ = (∑ i ∈ I, hit g x {i} σ τ) / v := by
  simp only [volume, hit, clusterTest, bondTest, count, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem volume_nonneg (x : V) (I : Finset V) {v : ℝ} (hv : 0 ≤ v) (σ τ : V → Bool) :
    0 ≤ volume g x I v σ τ := by
  rw [volume_eq]
  exact div_nonneg (Finset.sum_nonneg fun i _ => hit_nonneg g x {i} σ τ) hv

omit [Fintype V] in
theorem bondTest_local (D : Finset V) (F : Finset E → ℝ) {σ τ : V → Bool}
    (he : ∀ v ∈ D, σ v = τ v) : bondTest g D F σ = bondTest g D F τ := by
  refine Finset.sum_congr rfl fun B hB => ?_
  have hb := Finset.mem_powerset.mp hB
  have ha : fkAligned g B σ ↔ fkAligned g B τ := by
    refine forall_congr' fun e => forall_congr' fun h => ?_
    rw [he _ (g.mem_edges.mp (hb h)).1, he _ (g.mem_edges.mp (hb h)).2]
  simp only [bondKernel, ha, weight_local g D σ τ he]

omit [Fintype V] in
theorem bondTest_flip (D : Finset V) (F : Finset E → ℝ) (σ : V → Bool) :
    bondTest g D F (fun v => !σ v) = bondTest g D F σ := by
  have hw : weight g D (fun v => !σ v) = weight g D σ := by
    rw [weight_eq]
    simp only [Graph.fieldWeight, zero_mul, add_zero,
      ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn_neg, mul_neg, neg_mul, neg_neg]
  have he (B : Finset E) : fkAligned g B (fun v => !σ v) ↔ fkAligned g B σ := by
    simp [fkAligned]
  simp only [bondTest, bondKernel, he, hw]

theorem clusterTest_symm (F : Finset E → ℝ) (σ τ : V → Bool) :
    clusterTest g F σ τ = clusterTest g F τ σ := by
  have he : dissent τ σ = dissent σ τ := by ext; simp [ne_comm]
  rw [clusterTest, clusterTest, he, ← bondTest_flip _ _ _ σ]
  refine bondTest_local _ _ _ fun v hv => ?_
  have h := (mem_dissent σ τ v).mp hv
  cases h₁ : σ v <;> cases h₂ : τ v <;> simp_all

/-- Integrating out the spin colors recovers the free FK mass. -/
theorem bondTest_expansion (D : Finset V) (F : Finset E → ℝ) (H : (V → Bool) → ℝ) :
    Graph.spinAvg (fun σ => weight g D σ * (bondTest g D F σ * H σ)) =
      ∑ B ∈ (g.edges D).powerset, fkBond g D B * F B *
        Graph.spinAvg (fun σ => if fkAligned g B σ then H σ else 0) := by
  simp only [Graph.spinAvg, bondTest, Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun σ _ => ?_
  unfold bondKernel
  by_cases h : fkAligned g B σ
  · rw [ite_eq_left h, ite_eq_left h]
    have hw : 0 < weight g D σ := Real.exp_pos _
    field_simp
  · simp [h]

theorem bondTest_mass (D : Finset V) (F : Finset E → ℝ) :
    Graph.spinAvg (fun σ => weight g D σ * bondTest g D F σ) =
      ∑ B ∈ (g.edges D).powerset, fkMass g D B * F B := by
  have h := bondTest_expansion g D F (fun _ => 1)
  simpa only [fkMass, mul_one, mul_right_comm] using h

end UniqueCFT.Erasure

end
