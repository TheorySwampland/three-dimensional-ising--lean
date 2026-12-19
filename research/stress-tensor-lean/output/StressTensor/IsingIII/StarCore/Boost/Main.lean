module

public import UniqueCFT.Conformal.Modular.Bisognano.Identity
public import StressTensor.IsingIII.DoubleCone.Basic
public import StressTensor.IsingIII.FieldIdentity.Polynomial

/-! # Boosted real words in the right wedge -/

@[expose] public section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.Geometry UniqueCFT.GNS.Spectrum

private theorem boost_wedge (t : ℝ) (x : Point 2) (hx : x ∈ DoubleCone.wedge) :
    Diamond.boostEquiv 0 t x ∈ DoubleCone.wedge := by
  change GNS.rightWedge (Diamond.boostEquiv 0 t x)
  rw [← Modular.Bisognano.wedge_mem, Edge.boost_nullFrame]
  have hy : Wedge.boost (Real.exp t) (Diamond.nullFrame x) ∈
      Wedge.boost (Real.exp t) '' Wedge.region 0 :=
    ⟨Diamond.nullFrame x, Modular.Bisognano.wedge_mem.mpr hx, rfl⟩
  rwa [Wedge.boost_region (Real.exp_pos t), smul_zero] at hy

/-- A real boost preserves localization and the reverse-word identity
of an ordered wedge vector. -/
theorem boost_word (R : WightmanFamily 2) {n : ℕ} (u : GNS.WedgeWord n) (t : ℝ) :
    ∃ w : List RealTest, FieldIdentity.LocalWord DoubleCone.wedge w ∧
      GNS.Spectrum.boostUnitary R 0 t (u.vector R) = GNS.vector R w ∧
      GNS.vector R w.reverse = GNS.vector R w := by
  refine ⟨(List.ofFn u.f).map (Diamond.boostTest 0 t), ?_,
    boostUnitary_vector R 0 t (List.ofFn u.f), ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    have hu : Edge.Supported DoubleCone.wedge (u.f i) :=
      ⟨u.compact i, fun x hx => u.first i x hx⟩
    have hv := (Edge.supported_precompose (O := DoubleCone.wedge)
      (Diamond.boostEquiv 0 t).toHomeomorph (Diamond.boostTest_apply 0 t (u.f i))).mp hu
    apply hv.mono
    rintro _ ⟨x, hx, rfl⟩
    exact boost_wedge t x hx
  · have he := congrArg (GNS.Spectrum.boostUnitary R 0 t)
      (Modular.Bisognano.vector_reverse R u)
    simpa only [GNS.WedgeWord.vector, boostUnitary_vector, List.map_reverse] using he

end StressTensor.IsingIII.StarCore
