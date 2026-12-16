module

public import UniqueCFT.Conformal.FiniteChain.Result
public import UniqueCFT.Conformal.WordVacuum
public import UniqueCFT.Conformal.Domain.WordTensor
import SchwartzNuclear.HermiteNuclear

/-! The separability needed for the vacuum information laws follows
directly from the real Schwartz word construction. All word lengths
use the same Hilbert completion and the same normalized vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom TopologicalSpace

variable {d : ℕ} [NeZero d] (R : WightmanFamily d)

/-- The countable union of the fixed-arity word images is separable. -/
theorem separable_vector_range : IsSeparable (Set.range (vector R)) := by
  let W (n : ℕ) := Set.range (fun f : Fin n → Letter d => vector R (List.ofFn f))
  have hs : IsSeparable (⋃ n, W n) :=
    IsSeparable.iUnion fun n => isSeparable_range (continuous_vector_ofFn (n := n) R)
  apply hs.mono
  rintro _ ⟨u,rfl⟩
  exact Set.mem_iUnion.mpr ⟨u.length,u.get,congrArg (vector R) (List.ofFn_get u)⟩

/-- Every finite linear combination belongs to the span of the words. -/
theorem domain_le_span : domain R ≤ Submodule.span ℂ (Set.range (vector R)) := by
  rintro _ ⟨p,rfl⟩
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | single u a =>
    rw [Family.lift_single]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨u,rfl⟩)

/-- Separability of the actual Wightman word space. -/
instance separableSpace : SeparableSpace (space R) := by
  rw [← isSeparable_univ_iff]
  apply ((separable_vector_range R).span (R := ℂ)).closure.mono
  exact fun x _ => closure_mono (domain_le_span R) (dense_domain R x)

/-- Matrix chain, transfer, purification and modular duality at the
vacuum of the original Wightman family. -/
theorem vacuum_information : Entropy.PulseWord.Algebra.Vacuum (vacuum R) := by
  apply Entropy.PulseWord.Algebra.vacuum
  have h := congrArg Complex.re (vacuum_normalized R)
  rw [show (inner ℂ (vacuum R) (vacuum R)).re = ‖vacuum R‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _, Complex.one_re] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])

end UniqueCFT.GNS
end
