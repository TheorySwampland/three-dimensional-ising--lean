module

public import UniqueCFT.Entropy.Planar.Partition.Corner
public import UniqueCFT.Entropy.Planar.Partition.Span
import UniqueCFT.Entropy.WordDiagonal

/-! Countably many projection tests suffice on a separable Hilbert space.
For matrix units with abelian corner, apply this to the center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter TopologicalSpace Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {S : VonNeumannAlgebra H}

namespace Partition

omit [CompleteSpace H] in
/-- A bounded family contains a sequence dense for strong convergence. -/
theorem strong_sequence {B : Set (Op H)} (hB : B.Nonempty) {K : ℝ}
    (hk : 0 ≤ K) (hb : ∀ a ∈ B, ‖a‖ ≤ K) :
    ∃ p : ℕ → Op H, (∀ n, p n ∈ B) ∧ ∀ a ∈ B, ∃ j : ℕ → ℕ,
      ∀ v, Tendsto (fun n => p (j n) v) atTop (𝓝 (a v)) := by
  let F (a : B) (i : ℕ) := a.val (denseSeq H i)
  have : Nonempty B := hB.to_subtype
  have : Nonempty (range F) := (range_nonempty F).to_subtype
  let r := denseSeq (range F)
  choose u hu using fun n => (r n).property
  refine ⟨fun n => (u n).val, fun n => (u n).property, ?_⟩
  intro a ha
  let w : range F := ⟨F ⟨a,ha⟩, mem_range_self _⟩
  obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (range F) w)
  choose j hj using hy
  have hval : Tendsto (fun n => F (u (j n))) atTop (𝓝 (F ⟨a,ha⟩)) := by
    apply ((continuous_subtypeVal.tendsto w).comp ht).congr'
    exact Eventually.of_forall fun n => (congrArg Subtype.val (hj n)).symm.trans (hu _).symm
  exact ⟨j, PulseWord.Algebra.strong_of_dense (denseRange_denseSeq H) hk
    (fun _ => hb _ (u _).property) (tendsto_pi_nhds.mp hval)⟩

/-- Countable generation by projections requires no commutativity assumption. -/
theorem exists_generators (Z : VonNeumannAlgebra H) :
    ∃ p : ℕ → Op H, (∀ n, p n ∈ Z) ∧ (∀ n, IsStarProjection (p n)) ∧
      ∀ x : Op H, (∀ n, p n * x = x * p n) → x ∈ Z.commutant := by
  let B : Set (Op H) := {p | p ∈ Z ∧ IsStarProjection p}
  have hB : B.Nonempty := ⟨0, zero_mem _, IsStarProjection.zero _⟩
  obtain ⟨p, hp, hd⟩ := strong_sequence hB zero_le_one fun a ha => ha.2.norm_le
  refine ⟨p, fun n => (hp n).1, fun n => (hp n).2, ?_⟩
  intro x hx
  apply commute_of_projections
  intro a ha h
  obtain ⟨j, hj⟩ := hd a ⟨ha,h⟩
  apply ContinuousLinearMap.ext
  intro v
  apply tendsto_nhds_unique_of_eventuallyEq (hj (x v)) ((x.continuous.tendsto _).comp (hj v))
  exact Eventually.of_forall fun n => DFunLike.congr_fun (hx (j n)) v

end Partition

namespace CountableUnits

variable (u : CountableUnits S)

/-- Add commuting projections to countable matrix units. -/
theorem matrix (Z : VonNeumannAlgebra H) (hZ : Z ≤ S)
    (hcomm : ∀ a ∈ Z, ∀ b ∈ Z, Commute a b)
    (hcentral : ∀ a ∈ Z, ∀ i j, Commute a (u.e i j))
    (hgen : ∀ x : Op H, (∀ i j, u.e i j * x = x * u.e i j) →
      x ∈ Z.commutant → x ∈ S.commutant) : Nonempty (CountableMatrix S) := by
  obtain ⟨p,hp,hj,hg⟩ := Partition.exists_generators Z
  exact ⟨⟨u, p, fun i => hZ (hp i), hj, fun i j => hcomm _ (hp i) _ (hp j),
    fun i => hcentral _ (hp i), fun x hx hy => hgen x hx (hg x hy)⟩⟩

/-- An abelian first corner is enough to supply all multiplicity tests. -/
theorem matrix_of_corner (h : AbelianCorner (u.e 0 0) S) : Nonempty (CountableMatrix S) := by
  let Z := PulseWord.Algebra.meet S S.commutant
  refine u.matrix Z (fun _ ha => ha.1) ?_ ?_ (u.generated_of_corner Z (u.corner_lift h))
  · intro a ha b hb
    exact VonNeumannAlgebra.mem_commutant_iff.mp hb.2 _ ha.1
  · intro a ha i j
    exact (VonNeumannAlgebra.mem_commutant_iff.mp ha.2 _ (u.mem i j)).symm

end CountableUnits
end UniqueCFT.Entropy.Planar
end
