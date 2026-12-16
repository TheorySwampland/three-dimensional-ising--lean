module

public import UniqueCFT.Lattice.Planar.Face
public import UniqueCFT.Lattice.Planar.FiniteSeam
public import UniqueCFT.Lattice.Planar.FlatIntersection
public import UniqueCFT.Geometry.Pulse.FlatSection
public import UniqueCFT.Geometry.Pulse.FlatStability
public import UniqueCFT.Entropy.Planar.Compact

/-! Compactly supported matrix factors on a development of an open
subset of a strict Cauchy graph. For each compact test region we
approximate the graph, not the spacetime algebra. The faces on the
approximating graph give commuting algebras, and the seam theorem
recovers the whole causal shadow of the original test region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant S.net.alg)

include hμ hd hT

theorem face_generate {I : Finset Flat} {g : Slice} (hg : Flat.Pieces I g.speed g.height)
    {U B : Set Point} (hu : IsOpen U) (ho : IsOpen B) (hk : IsCompact (closure B))
    (hp : ∀ x ∈ U, ∀ y ∈ g.graph, ¬spacelike x y → y ∈ B) :
    S.net.alg U ≤ S.net.alg (⋃ i : ↥I, hg.face B i) := by
  let W := ⋃ i : ↥I, hg.face B i
  have hw : IsOpen W := isOpen_iUnion (hg.face_open ho)
  have ht : ∀ i ∈ Flat.ties I, Nonempty (FlatSeam S.net (Flat.seam B i)) := by
    rintro ⟨a,b⟩ hi
    obtain ⟨⟨ha,_⟩,hn⟩ := Flat.mem_ties.mp hi
    exact FlatSeam.exists_intersection S (hg.strict ⟨a,ha⟩) (Ne.symm hn) hk
  have he : g.graph ∩ B ⊆ S.net.localRegion (S.net.alg W) :=
    D.finite_seam (ν := ν) hμ e hd hT g B W ho _ _ ht fun _ hx hn =>
      S.net.mem_localRegion_of_open _ hw le_rfl (hg.cover hx hn)
  exact (D.propagates (ν := ν) hμ e hd hT g U _ hu (S.net.isOpen_localRegion _)
    (fun x hx y hy hn => he ⟨hy,hp _ hx _ hy hn⟩)).trans (S.net.localRegion_le _)

variable [TopologicalSpace.SeparableSpace H]

theorem compactTests_of_slice (hl : Local S.net.alg) {V : Set Point} (ho : IsOpen V)
    (f : Slice) (hf : ∀ x ∈ V, ∀ y ∈ f.graph, ¬spacelike x y → y ∈ V) :
    Nonempty (CompactTests S.net V) := by
  let := space_nontrivial globalGerm μ.toMeasure
  let : Nontrivial H := e.injective.nontrivial
  apply compactTests_of_pieces hl ho
  intro U hu hk hv
  obtain ⟨I, g, hg, hp⟩ := f.flat_causal hk ho (fun x hx => hf x (hv hx))
  let K := {y ∈ g.graph | ∃ x ∈ closure U, ¬spacelike x y}
  have hK : IsCompact K := g.compact_causal hk
  have hKV : K ⊆ V := by
    rintro y ⟨hy,x,hx,hn⟩
    exact hp x hx y hy hn
  obtain ⟨r, hr, hs⟩ := hK.exists_cthickening_subset_open ho hKV
  let B := thickening r K
  have hB : IsOpen B := isOpen_thickening
  have he : closure B ⊆ cthickening r K :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have hc : IsCompact (closure B) := hK.cthickening.of_isClosed_subset isClosed_closure he
  let σ := (Fintype.equivFin ↥I).symm
  refine ⟨_, fun i => hg.face B (σ i), fun i => hg.face_open hB _, ?_,
    fun i => hg.face_compact hc _, fun i => (hg.face_closure _).trans (he.trans hs),
    fun i j hij => hg.face_spacelike _ _ (σ.injective.ne hij), ?_⟩
  · intro i
    exact D.face_matrix (ν := ν) hμ e hd g I _ (hg.strict (σ i)) hB hc
  · refine (D.face_generate (ν := ν) hμ e hd hT hg hu hB hc ?_).trans (S.net.mono ?_)
    · exact fun x hx y hy hn => self_subset_thickening hr K ⟨hy, x, subset_closure hx, hn⟩
    · apply iUnion_subset
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact subset_iUnion (fun i => hg.face B (σ i)) j

end UniqueCFT.Entropy.Planar.Records
end
