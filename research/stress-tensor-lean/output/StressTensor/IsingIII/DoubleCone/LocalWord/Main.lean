module

public import StressTensor.IsingIII.DoubleCone.LocalWord.Basic
public import StressTensor.IsingIII.DoubleCone.Graph.Operator
public import StressTensor.IsingIII.DoubleCone.Magnetic.Main
public import UniqueCFT.Conformal.Modular.Bisognano.Space

/-! From the action on real magnetic words to the original magnetic
algebras. Both graphs are closed from the words of their own region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Geometry.Wedge (conjugate)
open FieldIdentity

#check @Graph.of_push
#check @Magnetic.localAlg
#check @Modular.Bisognano.wedge_mem
#check @Modular.Bisognano.right

/-- The local graph-core assertion needed for the magnetic tests of O. -/
def MagneticCore (R : WightmanFamily 2) (O : Set (Point 2)) : Prop :=
  ∀ f : RealTest, Window.Local O f →
    Magnetic.graph R f = (Submodule.span ℂ {p | ∃ v, LocalWord O v ∧
      p = (GNS.vector R v, GNS.vector R (f :: v))}).topologicalClosure

variable {R : WightmanFamily 2} {Δ : ℝ} {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

/-- The two algebraic polynomial domains correspond before taking any closure. -/
theorem ActsOnWords.polynomial_map (hV : ActsOnWords Δ V) :
    (polynomial R cone).map V.toLinearEquiv.toLinearMap = polynomial R wedge := by
  rw [polynomial, polynomial, Submodule.map_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, push_word Δ hv, hV v hv⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨_, pull_word Δ hu, rfl⟩, hV.pullback hu⟩

/-- The same word action transports any graph whose second coordinates
satisfy the indicated local action. This also applies to a stress insertion. -/
theorem ActsOnWords.transport (hV : ActsOnWords Δ V)
    {G H : Submodule ℂ (GNS.space R × GNS.space R)} {Y Z : List RealTest → GNS.space R}
    (hc : G = (Submodule.span ℂ {p | ∃ v, LocalWord cone v ∧
      p = (GNS.vector R v, Y v)}).topologicalClosure)
    (hw : H = (Submodule.span ℂ {p | ∃ v, LocalWord wedge v ∧
      p = (GNS.vector R v, Z v)}).topologicalClosure)
    (he : ∀ v, LocalWord cone v → V (Y v) = Z (v.map (magneticPush Δ))) :
    Graph.Transport V G H :=
  Graph.of_push (P := LocalWord cone) (Q := LocalWord wedge)
    (X := fun v => GNS.vector R v) (X' := fun v => GNS.vector R v) (Y := Y) (Y' := Z)
    V (List.map (magneticPush Δ)) hc hw
    (fun _ hv => push_word Δ hv) (fun _ hu => push_word_onto Δ hu) hV he

theorem ActsOnWords.graph (hV : ActsOnWords Δ V) (hc : MagneticCore R cone)
    (hw : MagneticCore R wedge) {f : RealTest} (hf : Window.Local cone f) :
    Graph.Transport V (Magnetic.graph R f) (Magnetic.graph R (magneticPush Δ f)) := by
  refine hV.transport (Y := fun v => GNS.vector R (f :: v))
    (Z := fun v => GNS.vector R (magneticPush Δ f :: v))
    (hc f hf) (hw _ (magneticPush_local Δ hf)) ?_
  intro v hv
  refine hV (f :: v) ?_
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact hf
  exact hv k hk

/-- The original local algebra is carried onto the original wedge algebra. -/
theorem ActsOnWords.localAlg (hV : ActsOnWords Δ V) (hc : MagneticCore R cone)
    (hw : MagneticCore R wedge) :
    conjugate V (Edge.localAlg R cone) = Edge.localAlg R wedge := by
  apply Magnetic.localAlg
  · intro f hf
    exact ⟨_, magneticPush_local Δ hf, hV.graph hc hw hf⟩
  · intro g hg
    have hf := magneticPull_local Δ hg
    have he := hV.graph hc hw hf
    rw [magneticPush_pull Δ hg] at he
    exact ⟨_, hf, he⟩

theorem wedge_eq_right (R : WightmanFamily 2) :
    Edge.localAlg R wedge = Modular.Bisognano.right R := by
  have he : wedge = Diamond.nullFrame ⁻¹' Geometry.Wedge.region 0 :=
    Set.ext fun x => (Modular.Bisognano.wedge_mem (x := x)).symm
  exact congrArg (Edge.localAlg R) he

theorem ActsOnWords.right (hV : ActsOnWords Δ V) (hc : MagneticCore R cone)
    (hw : MagneticCore R wedge) :
    conjugate V (Edge.localAlg R cone) = Modular.Bisognano.right R :=
  (hV.localAlg hc hw).trans (wedge_eq_right R)

#check @ActsOnWords.polynomial_map
#print axioms ActsOnWords.polynomial_map
#check @ActsOnWords.transport
#print axioms ActsOnWords.transport
#check @ActsOnWords.graph
#print axioms ActsOnWords.graph
#check @ActsOnWords.localAlg
#print axioms ActsOnWords.localAlg
#check @wedge_eq_right
#print axioms wedge_eq_right
#check @ActsOnWords.right
#print axioms ActsOnWords.right

end StressTensor.IsingIII.DoubleCone
end
