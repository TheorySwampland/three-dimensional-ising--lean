module

public import StressTensor.Joint.Data
import UniqueCFT.Lattice.Observation.CellSupport
import UniqueCFT.Lattice.TwoPoint.Pointwise

/-! A common shell radius for all slots, chosen in physical coordinates.
The one extra lattice layer at its outer edge is included throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ι : Type*} {k m : ℕ} {ρ : ℝ} {a : ℕ → ℝ}

/-- Twice the shell radius must be smaller than every pairwise distance. -/
def Apart (x : ι → Point 2) (ρ : ℝ) : Prop :=
  ∀ i j, i ≠ j → 2 * ρ < dist (x i) (x j)

theorem eventually_apart [Finite ι] {x : ι → Point 2} (hx : Function.Injective x) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, Apart x ρ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0 : ℝ)) (s := Set.Ioi 0) tendsto_id).const_mul (2 : ℝ)
  exact (ht.eventually_lt_const (dist_pos.mpr (hx.ne h))).mono fun _ e _ => e

theorem apart_mixed {x : Config 2 k} {y : Config 2 m} (h : IsSeparated x y) :
    ∃ ρ > 0, Apart (Sum.elim x y) ρ := by
  have hi : Function.Injective (Sum.elim x y) := Sum.elim_injective.mpr (separated_iff.mp h)
  exact ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
    (eventually_apart hi)).exists

theorem layer_tendsto (ha : IsVanishingMesh a) (hρ : 0 < ρ) :
    Tendsto (fun j => a j * (layer ρ (a j) : ℝ)) atTop (𝓝 ρ) := by
  have h := UniqueCFT.tendsto_floor_distance ha hρ (v := fun _ => ρ) tendsto_const_nhds
  simpa only [layer, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_zero] using h.add ha.2

theorem layer_large (ha : IsVanishingMesh a) (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, 1 < layer ρ (a j) := by
  filter_upwards [ha.2.eventually_lt (layer_tendsto ha hρ) hρ] with j hj
  exact_mod_cast (lt_of_mul_lt_mul_left (by simpa using hj :
    a j * (1 : ℝ) < a j * (layer ρ (a j) : ℝ)) (ha.1 j).le)

theorem inner_layer (ha : IsVanishingMesh a) (hρ : 0 < ρ) (b : ℕ) (hb : 0 < b) :
    ∃ s > 0, ∀ᶠ j in atTop, 1 < layer s (a j) ∧ b * layer s (a j) ≤ layer ρ (a j) := by
  let s : ℝ := ρ / (2 * b)
  have hs : 0 < s := by unfold s; positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlt : (b : ℝ) * s < ρ := by unfold s; field_simp; linarith
  have ht := ((layer_tendsto ha hs).const_mul (b : ℝ)).eventually_lt
    (layer_tendsto ha hρ) hlt
  refine ⟨s, hs, (layer_large ha hs).and ?_⟩
  filter_upwards [ht] with j hj
  rw [mul_left_comm] at hj
  exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 j)).mp hj).le

theorem Apart.eventually [Finite ι] {x : ι → Point 2} {o : ℕ → ι → Site}
    (h : Apart x ρ) (ha : IsVanishingMesh a) (hρ : 0 < ρ)
    (ho : ∀ i, Tendsto (fun j => latticePoint (a j) (o j i)) atTop (𝓝 (x i))) :
    ∀ᶠ j in atTop, ∀ i l, i ≠ l →
      2 * layer ρ (a j) ≤ latticeRadius (o j i - o j l) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
  by_cases hil : i = l
  · exact Eventually.of_forall fun _ hn => (hn hil).elim
  have ht := ((layer_tendsto ha hρ).const_mul 2).eventually_lt ((ho i).dist (ho l))
    (h i l hil)
  filter_upwards [ht] with j hj _
  rw [UniqueCFT.Observation.site_distance (ha.1 j), mul_left_comm] at hj
  exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 j)).mp hj).le

end StressTensor.Joint
end
