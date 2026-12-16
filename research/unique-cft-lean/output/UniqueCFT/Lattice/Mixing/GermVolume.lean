module

public import UniqueCFT.Lattice.Mixing.GermLimit
public import UniqueCFT.Lattice.Transfer.Screen
public import UniqueCFT.Lattice.Sharp.Volume

/-!
# Noisy volume separators in the critical state

The estimate is uniform in the cell partition and in both local tests.
Taking the thermodynamic limit needs only the same finite set of sites
as the report and its two tests.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter MeasureTheory ProbabilityTheory Mixing Observation
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius eventually_subset_box)

universe w

variable {I κ : Type*} [Fintype I] [DecidableEq κ] {T : Finset Site}

theorem reads_cell_readout (π : I → κ) (a : ℝ) (x : I → Site) (hx : ∀ i, x i ∈ T) :
    Reads T (Sharp.readout π a (Gibbs.spin x)) := by
  intro σ τ he
  simp only [Sharp.readout, Gibbs.spin, fun i => he _ (hx i)]

theorem record_readout_box (π : I → κ) (a : ℝ) (x : I → Site) (hx : ∀ i, x i ∈ T)
    {n : ℕ} (hT : T ⊆ box n) :
    record (Sharp.readout π a (Gibbs.spin x)) ∘ boxRead n T =
      Sharp.readout π a (Gibbs.spin fun i => (⟨x i, hT (hx i)⟩ : ↥(box n))) := by
  funext σ
  rw [Function.comp_apply, boxRead, (reads_cell_readout π a x hx).record_eq]
  have he (i : I) : extendSpin (box n) σ (x i) = σ ⟨x i, hT (hx i)⟩ := by
    rw [extendSpin, dite_eq_left (hT (hx i))]
  simp only [Sharp.readout, Gibbs.spin, he]

private theorem record_test_box {A : Finset Site} {u : SpinConfiguration → ℝ}
    (hu : SpinLocal A u) (ha : A ⊆ T) {n : ℕ} (hT : T ⊆ box n) (B : Finset ↥(box n))
    (hb : ∀ i : ↥(box n), i.val ∈ A → i ∈ B) :
    SpinLocal B (record u ∘ boxRead n T) := by
  intro σ τ he
  have hr : Reads T u := hu.mono ha
  rw [Function.comp_apply, Function.comp_apply, boxRead, boxRead, hr.record_eq, hr.record_eq]
  apply hu
  intro i hi
  have h : i ∈ box n := hT (ha hi)
  simpa only [extendSpin, dite_eq_left h] using he ⟨i,h⟩ (hb ⟨i,h⟩ hi)

/-- A fixed finite report estimates every signed pairing across the annulus
in the genuine critical state. The finite prior may include additional sites. -/
theorem exists_volume_separator (ν : CriticalState) (k : ℕ) (hk : 0 < k) {B ε : ℝ}
    (hB : 1 ≤ B) (he : 0 < ε) :
    ∃ (K : ℕ) (δ R₀ : ℝ), 1 ≤ K ∧ 0 < δ ∧ 1 ≤ R₀ ∧
      ∀ (o : Site) (r R d : ℕ), R₀ ≤ R → r + 4 * d ≤ R → R ≤ k * d →
      ∀ ℓ : ℝ, (K : ℝ) * ℓ ≤ R → (R : ℝ) ≤ 2 * K * ℓ →
      ∀ {I : Type} [Fintype I] (x : I → Site), Function.Injective x →
        (Fintype.card I : ℝ) ≤ B * (R : ℝ)^3 →
        (∀ j : Site, r + d ≤ latticeRadius (j - o) → latticeRadius (j - o) + d ≤ R →
          j ∈ Set.range x) →
        ∀ {κ : Type w} [Fintype κ] [DecidableEq κ] (π : I → κ), Function.Surjective π →
        (∀ i j, π j = π i → (latticeRadius (x i - x j) : ℝ) ≤ δ * R) →
        ∀ A H T : Finset Site, (∀ i ∈ A, latticeRadius (i - o) ≤ r) →
        (∀ i ∈ H, R ≤ latticeRadius (i - o)) → A ⊆ T → H ⊆ T → (∀ i, x i ∈ T) →
        ReportGap ν T A H (Sharp.readout π (Sharp.amplitude ν ℓ) (Gibbs.spin x)) ε := by
  obtain ⟨K, δ, R₀, hK, hδ, hR₀, h⟩ :=
    Sharp.exists_volume_separator.{w} ν k hk hB he
  refine ⟨K, δ, R₀, hK, hδ, hR₀, ?_⟩
  intro o r R d hR hr hkd ℓ hℓ₁ hℓ₂ I _ x hx hn hobs κ _ _ π hπ hd A H T hi ho
    ha hh ht u v hu hv hu' hv'
  apply atom_gap_of_eventually
  have htop : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  filter_upwards [eventually_subset_box T,
    htop.eventually (h o r R d hR hr hkd ℓ hℓ₁ hℓ₂ x hx hn hobs)] with n hT hp
  rw [record_readout_box _ _ x ht hT]
  have lu := record_test_box hu ha hT (inside (box n) o r) fun i h' => mem_inside.mpr (hi _ h')
  have lv := record_test_box hv hh hT (outside (box n) o R) fun i h' => mem_outside.mpr (ho _ h')
  exact hp (fun i => ⟨x i, hT (ht i)⟩) (fun _ => rfl) π hπ hd _ _
    Finset.Subset.rfl Finset.Subset.rfl _ _ lu lv (fun _ => hu' _) (fun _ => hv' _)

end UniqueCFT.Transfer
end
