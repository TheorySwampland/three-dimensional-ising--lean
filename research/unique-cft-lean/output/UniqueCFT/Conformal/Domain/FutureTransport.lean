module

public import UniqueCFT.Conformal.Domain.FutureCone

/-! Transport of a closed magnetic field graph from its vacuum
vector. Both tests are shifted into a single fixed cone. Their
inverse translations are handled by the word graph directly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open GNS.Spectrum Filter UniqueCFT.Geometry Entropy.PulseWord.Algebra

variable {R : WightmanFamily 2} {f g : RealTest} {U : Wedge.Motion (GNS.space R)}
    {r : ℝ}

theorem graph_translate_iff (R : WightmanFamily 2) (p : Point 2) (f : RealTest)
    (x y : GNS.space R) :
    Double.pair (GNS.translation R p x) (GNS.translation R p y) ∈
        Edge.graph R (GNS.shift p f) ↔
      Double.pair x y ∈ Edge.graph R f := by
  let T := GNS.translationUnitary R p
  let σ := Edge.translateLetter p
  have h : Edge.Relabel R T σ := Edge.translation_relabel R p
  constructor
  · intro hx
    have hh := h.symm.graph_map (f := σ f) (z := Double.pair (T x) (T y)) hx
    change Double.pair (T.symm (T x)) (T.symm (T y)) ∈ Edge.graph R (σ.symm (σ f)) at hh
    rwa [T.symm_apply_apply,T.symm_apply_apply,Equiv.symm_apply_apply] at hh
  · intro hx
    exact h.graph_map hx

theorem future_graph
    (hreg : ∀ f : RealTest, HasCompactSupport (⇑f) → Nonempty (Edge.Regular R f))
    {M : VonNeumannAlgebra (GNS.space R)}
    (hM : futureAlgebra R ≤ M)
    (hc : Modular.Cyclic M.commutant (GNS.vacuum R))
    (hp : PastStable (Edge.clock R) M)
    (hr : 0 < r)
    (ht : ∀ p : Point 2, ∀ z, U (GNS.translation R p z) = GNS.translation R (r • p) (U z))
    (hv : U (GNS.vacuum R) = GNS.vacuum R)
    (hs : Wedge.conjugate U M = M)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (ho : U (GNS.one R f) = GNS.one R g)
    {x y : GNS.space R} (hxy : Double.pair x y ∈ Edge.graph R f) :
    Double.pair (U x) (U y) ∈ Edge.graph R g := by
  have hl : Tendsto (fun t : ℝ => r * t) atTop atTop := tendsto_id.const_mul_atTop hr
  obtain ⟨t,hf',hg'⟩ := ((eventually_shift_future hf).and
    (hl.eventually (eventually_shift_future hg))).exists
  let p := t • Diamond.time
  have hg'' : Edge.Supported (Minkowski.openFutureCone 2) (GNS.shift (r • p) g) := by
    unfold p
    rw [smul_smul]
    exact hg'
  have ho' : U (GNS.one R (GNS.shift p f)) = GNS.one R (GNS.shift (r • p) g) := by
    have he (a : Point 2) (h : RealTest) :
        GNS.one R (GNS.shift a h) = GNS.translation R a (GNS.one R h) :=
      (GNS.translation_vector R a [h]).symm
    rw [he,he,ht,ho]
  obtain ⟨F⟩ := hreg _ hf'.1
  rw [← graph_translate_iff R (r • p),← ht,← ht]
  exact carries_graph hM hc hp (carries_of_conjugate hs.ge)
    hv hf' hg'' ho' F ((graph_translate_iff R p _ _ _).mpr hxy)

end UniqueCFT.Magnetic
end
