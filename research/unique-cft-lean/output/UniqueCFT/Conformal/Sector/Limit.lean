module

public import UniqueCFT.Conformal.Sector.Reading
public import UniqueCFT.Conformal.Modular.Limit.Interior
public import UniqueCFT.Analysis.Modular.Limit.Nested
public import UniqueCFT.Analysis.Modular.Limit.Window
public import UniqueCFT.Analysis.Modular.Complement

/-! Passage of a scalar reading under one-sided algebraic exhaustion
and a simultaneous integrable bound at the opposite end. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {V : ι → VonNeumannAlgebra H}

theorem Regular.tendsto (h : Regular Ω ξ M) (hl : Regular Ω ξ P) (hu : Regular Ω ξ Q)
    (ht : StrongOp (fun i => compression (localSpace (V i) Ω)) l
      (compression (localSpace M Ω)))
    (hp : ∀ᶠ i in l, P ≤ V i) (hq : ∀ᶠ i in l, V i ≤ Q) :
    Tendsto (fun i => value Ω ξ (V i)) l (𝓝 (value Ω ξ M)) := by
  classical
  let T := standard h.standardAt.1 h.standardAt.2
  let S (i : ι) := if hi : StandardAt (V i) Ω then standard hi.1 hi.2 else T
  have hs (i : ι) (hi : StandardAt (V i) Ω) : S i = standard hi.1 hi.2 :=
    dite_eq_left hi
  have hr : ∀ᶠ i in l, StandardAt (V i) Ω :=
    (hp.and hq).mono fun _ hi => (hl.between hu hi.1 hi.2).standardAt
  have ht' : StrongOp (fun i => transform (S i)) l (transform T) := by
    intro x
    apply (ht x).congr'
    filter_upwards [hr] with i hi
    simp only [hs i hi]
    rfl
  have ha : ∀ᶠ i in l, (standard hl.standardAt.1 hl.standardAt.2).toClosedSubmodule ≤
      (S i).toClosedSubmodule := by
    filter_upwards [hr,hp] with i hi hi'
    rw [hs i hi]
    exact localSpace_mono hi' _
  have hb : ∀ᶠ i in l, (S i).toClosedSubmodule ≤
      (standard hu.standardAt.1 hu.standardAt.2).toClosedSubmodule := by
    filter_upwards [hr,hq] with i hi hi'
    rw [hs i hi]
    exact localSpace_mono hi' _
  rw [value_eq h.standardAt]
  apply ((entropy_tendsto ht' ha hb hl.finite hu.finite).div_const (2*π)).congr'
  filter_upwards [hr] with i hi
  simp only [hs i hi,value_eq hi]

theorem Regular.tendsto_up (h : Regular Ω ξ M) (k : Regular Ω ξ N)
    (hc : CoreFor (eventual V l) M) (hl : ∀ᶠ i in l, N ≤ V i)
    (hu : ∀ᶠ i in l, V i ≤ M) :
    Tendsto (fun i => value Ω ξ (V i)) l (𝓝 (value Ω ξ M)) :=
  h.tendsto k h (nested_compression hc hu Ω) hl hu

theorem Regular.tendsto_down (h : Regular Ω ξ M) (k : Regular Ω ξ N)
    (hc : CoreFor (eventual (fun i => (V i).commutant) l) M.commutant)
    (hl : ∀ᶠ i in l, M ≤ V i) (hu : ∀ᶠ i in l, V i ≤ N) :
    Tendsto (fun i => value Ω ξ (V i)) l (𝓝 (value Ω ξ M)) := by
  apply h.tendsto h k _ hl hu
  apply compression_limit (S := standard h.standardAt.1 h.standardAt.2)
  · intro x hx
    exact innerLimit_of_eventually (hl.mono fun _ he => localSpace_mono he Ω hx)
  · change (localSpace M Ω).symplComp ≤ _
    rw [← localSpace_commutant h.standardAt.1]
    exact (eventual_inner hc Ω).trans (by
      intro x hx
      exact innerLimit_of_tendsto (mem_innerLimit.mp hx)
        (Eventually.of_forall fun i => commutant_le (V i) Ω (proj_mem _ _)))

end UniqueCFT.Entropy.Sector
end
