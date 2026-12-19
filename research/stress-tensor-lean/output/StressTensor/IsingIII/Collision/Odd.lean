module

public import StressTensor.IsingIII.Collision.Operator
import StressTensor.IsingIII.Collision.Domain.Main
import StressTensor.IsingIII.Collision.Expansion.Main
import StressTensor.IsingIII.Collision.Fusion.Main
import StressTensor.IsingIII.Collision.Pullback.Local
import StressTensor.IsingIII.Collision.Pullback.Main
import StressTensor.IsingIII.Collision.Symmetry.Main
import StressTensor.IsingIII.Collision.Witness.Main
import StressTensor.IsingIII.OPE.Calibration
import StressTensor.Magnetic

/-! The odd magnetic charge is already nonzero on four separated
insertions. At every small scale one of the two reflected configurations
works, with the same null direction throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Filter
open scoped ContDiff Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel} {m : ℕ}

/-- The first coefficient is nonzero at the fixed midpoint and the two
exterior points on the third axis at distances one and two. -/
theorem leading_ne {C : ℝ} (hm : 0 < m) (hΔ : 1 / 2 < Δ) (hC : 0 < C) :
    leading m (profile Δ C) base ≠ 0 := by
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ n =>
    rw [Symmetry.leading_eq n (Profile.smooth Δ C base_mem)]
    have hn : (n : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr n.succ_ne_zero
    exact mul_ne_zero hn (Witness.principal_ne n hΔ hC)

/-- Any neighborhood of the reference shape contains a four-point
counterexample at each sufficiently small positive collision scale.
The nonzero reading may come from either member of the mirror pair. -/
theorem odd_near (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K)
    (ho : Odd m) (hm : 2 ≤ m) {V : Set Space} (hV : V ∈ 𝓝 base) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ V, x ∈ region ∧
      (∀ b, Function.Injective (place b t x)) ∧
      ∃ b, (∑ j, D_m m K (place b t x) j null) ≠ 0 := by
  obtain ⟨ℓ, hD, hF, T, C, hC, hT, _⟩ := OPE.calibrated_fusion h
  have hΔ := (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1
  obtain ⟨U, hu, hbase, hr, hsep⟩ := Domain.neighborhood
  have hb : base ∈ U ∩ interior V := ⟨hbase, mem_interior_iff_mem_nhds.mpr hV⟩
  have hl := Expansion.eventually_nonzero (F := contrast K Δ) ho hm (hu.inter isOpen_interior)
    hb (leading_ne (by omega : 0 < m) hΔ hC)
    (fun _ hx => Profile.smooth Δ C (hr hx.1))
    (hsep.mono fun _ ht x hx => Pullback.smooth hK Δ (ht x hx.1))
    (fun _ hc hs => Fusion.uniform h hK ⟨hD, hF⟩ hC hT hc fun _ hx => hr (hs hx).1)
  filter_upwards [hsep, hl] with t hi hex
  obtain ⟨x, hx, hne⟩ := hex
  exact ⟨x, interior_subset hx.2, hr hx.1, hi x hx.1,
    Pullback.exists_nonzero hK Δ (hi x hx.1) hne⟩

/-- Four separated magnetic points suffice at every odd order above one. -/
theorem odd_witness (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K)
    (ho : Odd m) (hm : 2 ≤ m) :
    ∃ x : Config 2 4, Function.Injective x ∧ (∑ j, D_m m K x j null) ≠ 0 := by
  obtain ⟨t, x, _, _, hi, b, hne⟩ := (odd_near h hK ho hm univ_mem).exists
  exact ⟨place b t x, hi b, hne⟩

end StressTensor.IsingIII.Collision
end
