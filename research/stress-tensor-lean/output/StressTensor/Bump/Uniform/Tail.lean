module

public import StressTensor.Bump.Uniform.Main

/-! Uniform order on one common tail of an arbitrary countably generated
filter. The pointwise bounds may start at a different mesh for each test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool} {ι : Type*} {L : ι → Reading}
    {l : Filter ι} [l.IsCountablyGenerated]

theorem tail_bound (hK : IsCompact K)
    (ho : ∀ᶠ i in l, LinearOn (L i) K tf ∧ FiniteOrder (L i) K tf)
    (hb : ∀ H, Test K tf H → ∃ B : ℝ, ∀ᶠ i in l, |L i H| ≤ B) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in l, Estimate (L i) K tf N C := by
  by_contra hn
  have hbad (n : ℕ) : ∃ᶠ i in l, ¬Estimate (L i) K tf n n :=
    not_eventually.mp fun he => hn ⟨n, n, Nat.cast_nonneg _, he⟩
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  choose i hfail hmem hh using fun n =>
    ((hbad n).and_eventually ((eventually_mem_set.mpr (hs.mem n)).and ho)).exists
  have hi : Tendsto i atTop l := hs.tendsto hmem
  let U := fun n => L (i n)
  have hU (H) (hH : Test K tf H) : ∃ C : ℝ, ∀ n, |U n H| ≤ C := by
    obtain ⟨B, hB⟩ := hb H hH
    have hbound : IsBoundedUnder (· ≤ ·) atTop (fun n => |U n H|) :=
      isBoundedUnder_of_eventually_le (hi.eventually hB)
    obtain ⟨C, hC⟩ := hbound.bddAbove_range
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨N, C, _, h⟩ := uniform_bound (L := U) hK
    (fun n => (hh n).1) (fun n => (hh n).2) hU
  obtain ⟨m, hm⟩ := exists_nat_ge C
  let n := max m N
  apply hfail n
  intro H hH b hb hj
  exact (h n H hH b hb (fun j k p hp => hj j k p (hp.trans (le_max_right _ _)))).trans
    (mul_le_mul_of_nonneg_right (hm.trans (Nat.cast_le.mpr (le_max_left _ _))) hb)

theorem tail_order (hK : IsCompact K)
    (ho : ∀ᶠ i in l, LocalLinear (L i) K ∧ ∃ N, Mollifier.Order (L i) K N)
    (hb : ∀ H, IsTensorTest H → tsupport H ⊆ K → ∃ B : ℝ, ∀ᶠ i in l, |L i H| ≤ B) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in l, ∀ H, IsTensorTest H → tsupport H ⊆ K →
      ∀ b : ℝ, 0 ≤ b → Jets H N b → |L i H| ≤ C * b := by
  obtain ⟨N, C, hC, h⟩ := tail_bound (L := L) hK
    (ho.mono fun _ hi => ⟨hi.1.linearOn, order_iff.mpr hi.2⟩)
    (fun H hH => hb H hH.smooth hH.support)
  exact ⟨N, C, hC, h.mono fun _ hi H hH hs => hi H (test_of_support hH hs)⟩

end StressTensor.Bump.Uniform
end
