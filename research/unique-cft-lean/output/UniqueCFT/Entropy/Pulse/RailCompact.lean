module

public import UniqueCFT.Geometry.Pulse.Tilt
public import UniqueCFT.Entropy.Pulse.RailGuard
public import UniqueCFT.Entropy.Planar.Development
public import UniqueCFT.Entropy.Planar.Face

/-!
# Compact tests inside a tilted wedge

Each compact subset fits in a planar development contained in the
wedge. An interior development of a bounded planar window therefore
supplies an intermediate approximating algebra with compact support.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {N : Net H} {V : Set Point}

theorem compactTests_of_frame (ho : IsOpen V)
    (hi : ∀ K, IsCompact K → K ⊆ V → ∃ (f : Point ≃ₜ Point) (A : Set ℂ), IsOpen A ∧
      K ⊆ f '' develop A ∧ f '' develop A ⊆ V ∧
      ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B → Approximable (N.alg (f '' develop B))) :
    Nonempty (CompactTests N V) := by
  apply compactTests_of_inner ho
  intro U _ hk hs
  obtain ⟨f,A,hA,hu,hv,hf⟩ := hi _ hk hs
  have he : f.symm '' closure U ⊆ develop A := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hu hp
    simpa using hq
  obtain ⟨B,hB,hK,hBA,ht⟩ := interior_development hA (hk.image f.symm.continuous) he
  have hd : IsCompact (develop (closure B)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_develop isClosed_closure) (bounded_develop hK.isBounded)
  refine ⟨N.alg (f '' develop B), f '' develop (closure B),
    hf _ hB (hK.isBounded.subset subset_closure), hd.image f.continuous,
    (image_mono (develop_mono hBA)).trans hv, N.mono ?_,
    N.mono (image_mono (develop_mono subset_closure))⟩
  intro p hp
  exact ⟨_, ht (mem_image_of_mem _ (subset_closure hp)), f.apply_symm_apply p⟩

theorem compactTests_wedge (e : Point ≃ₜ Point) {g : ℝ → ℝ} {L M : ℝ}
    (hg : Continuous g) (hl : Slope g L) (hM : ∀ x, |g x| ≤ M)
    (hv : ∀ (r : ℝ) (hr : 0 < r) (c : ℝ) (B : Set ℂ), IsOpen B →
      Bornology.IsBounded B → Approximable (N.alg ((tilt hr c).trans e.symm '' develop B))) :
    Nonempty (CompactTests N (e ⁻¹' region g)) := by
  apply compactTests_of_frame ((isOpen_region _).preimage e.continuous)
  intro K hk hs
  obtain ⟨r,hr,A,hA,hu,he⟩ := tilt_cofinal e hg hl
    (fun x => (abs_le.mp (hM x)).1) (fun x => (abs_le.mp (hM x)).2) hk hs
  exact ⟨_,A,hA,hu,he,hv r hr (-M)⟩

/-! ## Compact tests on the two exterior wedges and the common tails -/

open Sweep
variable {a L : ℝ}

theorem RailTests.of_planar (h : PlanarLocal (planeNet N))
    (hu : ∀ (r : ℝ) (hr : 0 < r) (c : ℝ) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
      Approximable (N.alg ((tilt hr c).trans firstRail.symm '' develop B)))
    (hl : ∀ (r : ℝ) (hr : 0 < r) (c : ℝ) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
      Approximable (N.alg ((tilt hr c).trans (secondRail a).symm '' develop B))) :
    RailTests N a L where
  upper i := by
    obtain ⟨K,hK⟩ := i.property.upper
    obtain ⟨M,hM⟩ := i.val.bounded_g
    have hs : Slope i.val.g K := by
      intro x y
      rw [abs_sub_comm]
      exact hK x y
    exact compactTests_wedge (g := -i.val.g) (M := M) firstRail i.val.g_cont.neg hs.neg
      (fun x => by simpa only [Pi.neg_apply, abs_neg] using hM x) hu
  lower i := by
    obtain ⟨K,hK⟩ := i.property.lower
    obtain ⟨M,hM⟩ := i.val.bounded_k
    have hs : Slope i.val.k K := by
      intro x y
      rw [abs_sub_comm]
      exact hK x y
    exact compactTests_wedge (secondRail a) i.val.k_cont hs hM hl
  cap := compactTests_tails h _ _
  distant := compactTests_remote h _

end UniqueCFT.Entropy.Pulse
end
