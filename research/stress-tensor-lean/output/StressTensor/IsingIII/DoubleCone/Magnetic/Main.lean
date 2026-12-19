module

public import StressTensor.IsingIII.DoubleCone.Magnetic.Graph
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Transport of the original magnetic local algebra. Matching the closed
graphs of compact real tests in one direction gives an inclusion. The
reverse matching gives equality without a global permutation of tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Magnetic

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate conjugate_le)

variable {R : WightmanFamily 2} {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}
    {O P : Set (Point 2)}

/-- An operator preserving the target graphs pulls back to an operator
preserving the corresponding source graphs. -/
theorem guard_pull
    (h : ∀ f, Edge.Supported O f → ∃ g, Edge.Supported P g ∧
      ∀ x y, (x, y) ∈ graph R f ↔ (V x, V y) ∈ graph R g)
    {B : GNS.space R →L[ℂ] GNS.space R} (hb : B ∈ Edge.guards R P) :
    V.conjStarAlgEquiv.symm B ∈ Edge.guards R O := by
  refine ⟨?_, fun f hf z hz => ?_⟩
  · change star (V.conjStarAlgEquiv.symm B) = _
    exact (V.conjStarAlgEquiv.symm.map_star' B).symm.trans
      (congrArg V.conjStarAlgEquiv.symm hb.1.star_eq)
  obtain ⟨g, hg, he⟩ := h f hf
  have hg' := (he z.fst z.snd).mp hz
  have hbg := hb.2 g hg (Double.pair (V z.fst) (V z.snd)) hg'
  apply (he (V.symm (B (V z.fst))) (V.symm (B (V z.snd)))).mpr
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact hbg

/-- A matching for each source window suffices for one inclusion. -/
theorem localAlg_le
    (h : ∀ f, Edge.Supported O f → ∃ g, Edge.Supported P g ∧
      ∀ x y, (x, y) ∈ graph R f ↔ (V x, V y) ∈ graph R g) :
    conjugate V (Edge.localAlg R O) ≤ Edge.localAlg R P := by
  intro A ha
  rw [mem_conjugate, Edge.mem_localAlg] at ha
  apply (Edge.mem_localAlg R).mpr
  intro B hb
  apply V.conjStarAlgEquiv.symm.injective
  rw [map_mul, map_mul]
  exact ha _ (guard_pull h hb)

/-- The two directions can choose witnesses independently. Both use the
same unitary on the original GNS Hilbert space. -/
theorem localAlg
    (h : ∀ f, Edge.Supported O f → ∃ g, Edge.Supported P g ∧
      ∀ x y, (x, y) ∈ graph R f ↔ (V x, V y) ∈ graph R g)
    (k : ∀ g, Edge.Supported P g → ∃ f, Edge.Supported O f ∧
      ∀ x y, (x, y) ∈ graph R f ↔ (V x, V y) ∈ graph R g) :
    conjugate V (Edge.localAlg R O) = Edge.localAlg R P := by
  apply le_antisymm (localAlg_le h)
  apply (conjugate_le (u := V.symm)).mp
  apply localAlg_le
  intro g hg
  obtain ⟨f, hf, he⟩ := k g hg
  refine ⟨f, hf, fun x y => ?_⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (he (V.symm x) (V.symm y)).symm

/-- The same equality directly in the original doubled-space notation. -/
theorem localAlg_of_pairs
    (h : ∀ f : RealTest, HasCompactSupport (⇑f) → tsupport (⇑f) ⊆ O →
      ∃ g : RealTest, HasCompactSupport (⇑g) ∧ tsupport (⇑g) ⊆ P ∧
        ∀ x y, Double.pair x y ∈ Edge.graph R f ↔ Double.pair (V x) (V y) ∈ Edge.graph R g)
    (k : ∀ g : RealTest, HasCompactSupport (⇑g) → tsupport (⇑g) ⊆ P →
      ∃ f : RealTest, HasCompactSupport (⇑f) ∧ tsupport (⇑f) ⊆ O ∧
        ∀ x y, Double.pair x y ∈ Edge.graph R f ↔ Double.pair (V x) (V y) ∈ Edge.graph R g) :
    conjugate V (Edge.localAlg R O) = Edge.localAlg R P := by
  apply localAlg
  · intro f hf
    obtain ⟨g, hg, hs, he⟩ := h f hf.1 hf.2
    exact ⟨g, ⟨hg, hs⟩, he⟩
  · intro g hg
    obtain ⟨f, hf, hs, he⟩ := k g hg.1 hg.2
    exact ⟨f, ⟨hf, hs⟩, he⟩

end StressTensor.IsingIII.DoubleCone.Magnetic
end
