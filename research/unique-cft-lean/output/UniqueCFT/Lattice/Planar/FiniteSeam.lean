module

public import UniqueCFT.Lattice.Planar.Propagation
public import UniqueCFT.Lattice.Planar.FlatSeam
public import UniqueCFT.Geometry.Pulse.SliceCausal

/-! Remove finitely many planar seams on a spacelike graph. In one
step, the auxiliary plane through the seam is used only where all
causal contacts lie in the given open region. The inductive step
deletes another closed seam from that region. Intersections and
vertices therefore require no separate compatibility condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant N.alg)

include hμ hd hT

/-- Coverage of the graph on the open set away from one seam implies
coverage at the seam itself. The graph need not be piecewise affine. -/
theorem one_seam (f : Slice) (U V : Set Point) (ho : IsOpen U)
    {Γ : Set Point} (s : FlatSeam N Γ)
    (h : ∀ q ∈ f.graph ∩ U, q ∉ Γ → q ∈ N.localRegion (N.alg V)) :
    f.graph ∩ U ⊆ N.localRegion (N.alg V) := by
  let A := (s.frame ∘ plane) ⁻¹' {p | ∀ q ∈ f.graph, ¬spacelike p q → q ∈ U}
  have ha : IsOpen A := (f.open_causal ho).preimage (s.frame.continuous.comp continuous_plane)
  have hc : s.frame '' develop A ⊆ N.localRegion (N.alg V) := by
    apply D.frame_curve_region (ν := ν) hμ e hd s.frame.continuous s.motion s.covariant
      s.frame.isOpenMap s.curve ha
    intro z hz
    apply (D.from_horizontal (ν := ν) hμ e hd hT V).propagate (N.isOpen_localRegion _) f
    intro q hq hn
    exact h _ ⟨hq, hz.1 q hq hn⟩ (fun hq' => hn (s.away hz.2 hq'))
  intro x hx
  by_cases hΓ : x ∈ Γ
  · obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := s.horizontal hΓ
    apply hc
    refine ⟨plane z, ?_, rfl⟩
    change z ∈ plane ⁻¹' develop A
    rw [plane_develop]
    exact f.graph_mem_causal hx.1 hx.2
  · exact h x hx hΓ

/-- The closed seams may meet or cross. Each uses its own frame. -/
theorem finite_seam {ι : Type*} (f : Slice) (U V : Set Point) (ho : IsOpen U)
    (J : Finset ι) (Γ : ι → Set Point) (hg : ∀ i ∈ J, Nonempty (FlatSeam N (Γ i)))
    (h : ∀ q ∈ f.graph ∩ U, q ∉ ⋃ i ∈ J, Γ i → q ∈ N.localRegion (N.alg V)) :
    f.graph ∩ U ⊆ N.localRegion (N.alg V) := by
  classical
  induction J using Finset.induction_on generalizing U with
  | empty => exact fun q hq => h q hq (by simp)
  | @insert i J _ ih =>
    obtain ⟨s⟩ := hg i (Finset.mem_insert_self _ _)
    have hrest : f.graph ∩ (U \ Γ i) ⊆ N.localRegion (N.alg V) := by
      refine ih _ (ho.sdiff s.closed) (fun j hj => hg _ (Finset.mem_insert_of_mem hj)) ?_
      intro q hq hn
      apply h q ⟨hq.1, hq.2.1⟩
      rw [Finset.set_biUnion_insert, mem_union, not_or]
      exact ⟨hq.2.2, hn⟩
    exact D.one_seam (ν := ν) hμ e hd hT f U V ho s
      (fun _ hq hn => hrest ⟨hq.1, hq.2, hn⟩)

end UniqueCFT.Entropy.Planar.Records
end
