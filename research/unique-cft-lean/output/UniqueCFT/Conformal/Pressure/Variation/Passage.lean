module

public import UniqueCFT.Conformal.Pressure.Variation.Approach
public import UniqueCFT.Conformal.Pressure.Variation.Expense
public import UniqueCFT.Entropy.Pulse.Variation.Segments
public import UniqueCFT.Conformal.Strict.Result

/-! Arbitrarily narrow changes suffice for a whole flat interval.
The upper endpoint is approached from below by a finite chain in
both placements. The price estimate and the fixed motion of the
geometric segment give the exact comparison at the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer
open PulseWord PulseWord.Algebra Pressure UniqueCFT.Modular.Inclusion Set FiniteArm
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {R h τ k : ℝ} {K : Kinematics G}
    {U : Frames G.net G.vacuum h τ k} {V : RailMotion G.net G.vacuum R}
    {c : DiskSeam U R} {s : Speed R h τ k} {l p q r l' r' : Path}
    {d : Rejoins c V s} {D : RailSchedule G.net G.vacuum R} {v : Vacuum G.vacuum}
    {i : Bool} {m n : Index s p q}

theorem Segments.exact (hs : Segments d D v)
    (hf : FiniteContact G.net G.vacuum R) (hg : Gluing G.net R h τ k) (ht : TubeDuality G.net s)
    (e : FiniteMoves d D v) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (hm : m ≤ n) (hx : m.val (!i) = n.val (!i))
    (ha : LocalAlterations (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n)) :
    Matched (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n) := by
  let change : SingleChange (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n) :=
    SingleChange.of_frame i hm hm (moving_eq d he hw D v hx) (moving_eq d he hw' D v hx)
      (V.op * U.op l) (V.op * U.op l') (DiskSeam.fixes V U l) (DiskSeam.fixes V U l')
      (G.net.alg (middlePiece R h τ k p m.val).body)
      (G.net.alg (middlePiece R h τ k p n.val).body)
      (hs he hw m) (hs he hw n) (hs he hw' m) (hs he hw' n) ha
  have h₀ : Approximable (G.net.alg ∅) := by
    have h := spatial_approximable (c.cuts.test_left [])
    rwa [pathArm_nil] at h
  have h₁ := e.loss_finite (spatialRepresents v.unit) hg ht hf he hw m
  have h₂ := e.loss_finite (spatialRepresents v.unit) hg ht hf he hw' m
  exact ha.matched v (EmptyTest.of_net G.net h₀)
    (c.station V l p r).initial (c.station V l' p r').initial ⟨h₁,h₂⟩
    change.side change.first change.second change.unchanged change.unchanged'
    change.motion change.fixes change.initial change.final

theorem openings_of_narrow (C : CutData K.system) (hd : SidePrices K v c V s)
    (hs : Segments d D v) (hf : FiniteContact G.net G.vacuum R)
    (hg : Gluing G.net R h τ k) (ht : TubeDuality G.net s)
    (ho : NarrowOpenings d D v) : Openings d D v := by
  intro l p q r l' r' he hw hw' j i a b t hab hI
  obtain ⟨δ,P,hδ,hP,step⟩ := ho he hw hw' j i a b t hab hI
  refine ⟨δ,hδ,?_⟩
  intro β hβ hβ' m n hm hn hsingle
  refine hs.exact hf hg ht (hd.finiteMoves C d D) he hw hw' (hm.order hn hsingle.mono)
    (hm.same_fixed hn) ?_
  intro ε hε
  obtain ⟨η,hη,near⟩ := hn.simultaneous he hw hw' hI C hd d D hε
  obtain ⟨z,hz,hzn,herr,hchain⟩ := hm.approximate
    (r := Matched (placement d he hw D v) (placement d he hw' D v))
    hn he hδ hP hβ hη hsingle (step β hβ hβ')
  obtain ⟨h₁,h₂⟩ := near z hz hzn herr
  exact ⟨(m,m),(z,z),(placement d he hw D v).near_self m hε,
    (placement d he hw' D v).near_self m hε,h₁,h₂,hchain⟩

end UniqueCFT.Entropy.Pulse.Variation
end
