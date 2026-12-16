module

public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse

/-! Convergence at every order is rapid uniformly over unit readings
whose support fits into a fixed fraction of the available volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

variable {w a q T} [FiniteDimensional ℝ A]

theorem Solved.rapid (h : Solved w a q T) :
    ∃ M : ℕ, 0 < M ∧ ∀ (l : A →ₗ[ℝ] ℝ) (p : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e : Site → Y) (f : ↥(localized Y)),
      Reads (box m) f.val → (∀ y, |f.val y| ≤ 1) → (1+(j:ℝ))^p *
        |l (expect w a q T j x e (fun y => algebraMap ℝ A (f.val y)) -
          eval x (reverse w a q T (1 ⊗ₜ[ℝ] f)))| ≤ C := by
  have hs := h
  obtain ⟨M,hM,hF⟩ := hs
  refine ⟨M,hM,fun l p => ?_⟩
  obtain ⟨G,hG⟩ := hF l
  obtain ⟨C,hC,hb⟩ := hG.rapid p
  refine ⟨C,hC,fun j m hm x e f hf hg => ?_⟩
  have ht : Tendsto (fun i => row w a q T l i x e f.val) atTop
      (𝓝 (l (eval x (reverse w a q T (1 ⊗ₜ[ℝ] f))))) := by
    refine (h.limit_tmul 1 f x e l).congr fun i => ?_
    simp only [row_expect,eval_tmul,Algebra.algebraMap_eq_smul_one]
  rw [map_sub,←row_expect,←tendsto_nhds_unique (hG.limit f x e) ht]
  exact hb j m hm x e f hf hg

end UniqueCFT.Report.Arc.Posterior
end

