module

public import UniqueCFT.Lattice.Cluster.MonotoneBond
public import UniqueCFT.Lattice.Cluster.MonotoneFour
import NonGaussianQFT.Current.Split

/-!
# Domain and wiring monotonicity for the finite FK law

Enlarging the domain and imposing additional homogeneous spin constraints
both increase the expectation of every increasing nonnegative bond test.
The same comparison after exchanging the two spin constraints controls
the probability of the wiring event itself.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Expected value of a bond test with a spin constraint. -/
def fkWiredExpectation (D : Finset V) (P : (V → Bool) → Prop) (F : Finset E → ℝ) : ℝ :=
  (∑ B ∈ (g.edges D).powerset, fkWiredMass g D P B * F B) / fkWiredZ g D P

/-- Connection probability after independently identifying the spins
in each of the two endpoint sets. -/
def fkWiredConnection (D U W : Finset V) : ℝ :=
  (∑ B ∈ (g.edges D).powerset, if fkConnects g U W B then
    fkWiredMass g D (fkWired U W) B else 0) / fkWiredZ g D (fkWired U W)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma fkWired_nonempty (U W : Finset V) : ∃ σ, fkWired U W σ :=
  ⟨fun _ => false, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma xorClosed_true : XorClosed (V := V) (fun _ => True) :=
  fun _ _ _ _ => trivial

/-- A single ordering statement for nested domains and stronger wiring. -/
lemma fkWiredExpectation_mono {D D' : Finset V} (hD : D ⊆ D')
    {P Q : (V → Bool) → Prop} (hp : XorClosed P) (hq : XorClosed Q)
    (hqp : ∀ σ, Q σ → P σ) (hex : ∃ σ, Q σ)
    {F : Finset E → ℝ} (hn : 0 ≤ F) (hm : Monotone F) :
    fkWiredExpectation g D P F ≤ fkWiredExpectation g D' Q F := by
  have hep : ∃ σ, P σ := hex.imp hqp
  unfold fkWiredExpectation
  apply (div_le_div_iff₀ (fkWiredZ_pos g D hep) (fkWiredZ_pos g D' hex)).mpr
  rw [← fkWiredMass_sum, ← fkWiredMass_sum, mul_comm _ (∑ B ∈ (g.edges D).powerset,
    fkWiredMass g D P B)]
  exact holley_powerset (g.edges_mono hD) (fkWiredMass_nonneg g D P)
    (fkWiredMass_nonneg g D' Q) (fun _ hb C _ => fkWiredMass_lattice g hD hp hq hqp hb C)
    hn hm

/-- For a homogeneous spin constraint its probability under the free
spin law increases with the domain. -/
lemma fkWiredZ_mono {P : (V → Bool) → Prop} (hp : XorClosed P) :
    Monotone (fun D => fkWiredZ g D P / g.Z D 0) := by
  intro D D' hD
  apply (div_le_div_iff₀ (g.Z_pos D) (g.Z_pos D')).mpr
  rw [mul_comm _ (g.Z D 0), ← fkWiredZ_free, ← fkWiredZ_free]
  simp only [← fkWiredMass_sum]
  refine four_functions_powerset (g.edges_mono hD) _ _ _ _
    (fkWiredMass_nonneg g D P) (fkWiredMass_nonneg g D' _)
    (fkWiredMass_nonneg g D _) (fkWiredMass_nonneg g D' P) ?_
  intro B hb C _
  exact fkWiredMass_four g hD hp xorClosed_true (fun _ _ _ _ => trivial)
    (fun _ h _ => h) hb C

/-- The connection event with arbitrary homogeneous wiring. -/
lemma fkConnection_test_mono {D D' : Finset V} (hD : D ⊆ D')
    {P Q : (V → Bool) → Prop} (hp : XorClosed P) (hq : XorClosed Q)
    (hqp : ∀ σ, Q σ → P σ) (hex : ∃ σ, Q σ) (U W : Finset V) :
    (∑ B ∈ (g.edges D).powerset, if fkConnects g U W B then
      fkWiredMass g D P B else 0) / fkWiredZ g D P ≤
    (∑ B ∈ (g.edges D').powerset, if fkConnects g U W B then
      fkWiredMass g D' Q B else 0) / fkWiredZ g D' Q := by
  let F (B : Finset E) : ℝ := if fkConnects g U W B then 1 else 0
  have hn : 0 ≤ F := by
    intro B
    change 0 ≤ if fkConnects g U W B then (1 : ℝ) else 0
    split <;> norm_num
  have hm : Monotone F := by
    intro B C h
    by_cases hb : fkConnects g U W B
    · simp [F, hb, fkConnects_mono g U W h hb]
    · rw [show F B = 0 from ite_eq_right hb]
      exact hn C
  simpa only [fkWiredExpectation, F, mul_ite, mul_one, mul_zero] using
    fkWiredExpectation_mono g hD hp hq hqp hex hn hm

/-- Free FK connection probabilities increase with the domain. -/
lemma fkConnection_mono {D D' : Finset V} (hD : D ⊆ D') (U W : Finset V) :
    fkConnection g D U W ≤ fkConnection g D' U W := by
  simpa only [fkConnection, fkWiredMass_free, fkWiredZ_free] using
    fkConnection_test_mono g hD xorClosed_true xorClosed_true
      (fun _ _ => trivial) ⟨fun _ => false, trivial⟩ U W

/-- Wiring the two endpoint sets separately increases their connection
probability. Neither set is required to be disjoint from the other. -/
lemma fkConnection_le_wired (D U W : Finset V) :
    fkConnection g D U W ≤ fkWiredConnection g D U W := by
  simpa only [fkConnection, fkWiredConnection, fkWiredMass_free, fkWiredZ_free] using
    fkConnection_test_mono g (Finset.Subset.refl D) xorClosed_true (fkWired_xorClosed U W)
      (fun _ _ => trivial) (fkWired_nonempty U W) U W

lemma fkWiredConnection_mono {D D' : Finset V} (hD : D ⊆ D') (U W : Finset V) :
    fkWiredConnection g D U W ≤ fkWiredConnection g D' U W :=
  fkConnection_test_mono g hD (fkWired_xorClosed U W) (fkWired_xorClosed U W)
    (fun _ h => h) (fkWired_nonempty U W) U W

end UniqueCFT.Mixing

end
