module

public import UniqueCFT.Lattice.Report.Null.Dense
public import UniqueCFT.Lattice.Report.Null.Resampling.RealTower

/-! A continuous real functional sees a single spatial seminorm.
Its discrepancy under a sufficiently high translation difference
can therefore be killed by a fixed finite decay rate for resampling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter QFTModel.Ising3D Radial TensorProduct
open scoped Classical Topology TensorProduct

variable {Y A H : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup H] [Module ℝ H] {N : Submodule ℝ ↥(localized Y)}

def realDifference (N : Submodule ℝ ↥(localized Y)) (i : Site) : Prop :=
  let _ := localTopology Y
  FiniteDifference N (shiftMap Y i - 1)

theorem realDifference_of_resampling (a : Y) (i : Site) (U : ℕ → Module.End ℝ ↥(localized Y))
    (hu : ∀ j f, f - U j f ∈ N)
    (hb : ∀ p, ∃ d : ℕ, ∀ f : ↥(localized Y),
      (∃ C : ℝ, ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d * |(U k f).val x| ≤ C) →
      Tendsto (fun k => gauge p (U k f)) atTop (𝓝 0))
    (hx : ∀ d : ℕ, ∃ k : ℕ, ∀ f : ↥(localized Y), ∀ j, Reads (box j) f.val →
      ∃ C : ℝ, ∀ m : ℕ, ∀ x, (1+(m:ℝ))^d *
        |(U m (((shiftMap Y i-1)^k) f)).val x| ≤ C) :
    realDifference N i := by
  let _ := localTopology Y
  intro l hl hn
  obtain ⟨p,C,hC,he⟩ := gauge_bound_of_continuous hl
  obtain ⟨d,hd⟩ := hb p
  obtain ⟨k,hk⟩ := hx d
  let T : Module.End ℝ ↥(localized Y) := shiftMap Y i - 1
  have hg (f : ↥(localized Y)) (j : ℕ) (hf : Reads (box j) f.val) :
      l ((T^k) f) = 0 := by
    let x := (T^k) f
    have hv (m : ℕ) : l x = l (U m x) := by
      have h₁ := hn _ (hu m x)
      rwa [map_sub,sub_eq_zero] at h₁
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    have ht := (hd x (hk f j hf)).const_mul C
    rw [mul_zero] at ht
    apply ge_of_tendsto' ht
    intro m
    exact (congrArg abs (hv m)).trans_le (he _)
  have hc (j : ℕ) : Continuous ((T^j) : Module.End ℝ ↥(localized Y)) := by
    induction j with
    | zero => rw [pow_zero]; exact continuous_id
    | succ j ih => rw [pow_succ']; exact (difference_continuous Y i).comp ih
  refine ⟨k,fun f => ?_⟩
  have ht := ((hl.comp (hc k)).tendsto f).comp (boxCut_limit a f)
  exact tendsto_nhds_unique ht ((tendsto_const_nhds (x := (0:ℝ))).congr fun j =>
    (hg _ j (boxCut_reads a j f)).symm)

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ H]
    {B : Base A} {D : Mode ℝ ↥(localized Y) N H}
    {Q : System B (D.scalar A)} {i : Site}

theorem System.difference (Q : System B (D.scalar A))
    (hi : D.incl = N.subtype) (h : realDifference N i)
    (hS : ∀ x ∈ LinearMap.range Q.σ, shiftA A Y i x ∈ LinearMap.range Q.σ)
    {L : A ⊗[ℝ] ↥(localized Y) →ₗ[A] A ⊗[ℝ] H}
    (hl : let _ := localTopology Y; ScalarRead L) (hz : ∀ x, L (Q.σ x) = 0) :
    ∃ k : ℕ, ∀ f, L (((shiftA A Y i-1)^k) f) = 0 := by
  let _ := localTopology Y
  let T : Module.End ℝ ↥(localized Y) := shiftMap Y i - 1
  have he : T.baseChange A = shiftA A Y i - 1 := by
    rw [show T = shiftMap Y i - 1 from rfl,LinearMap.baseChange_sub,LinearMap.baseChange_one]
    rfl
  rw [←he]
  refine FiniteDifference.lift (N := N) (B := B) (M := LinearMap.range Q.σ)
    h (difference_continuous Y i) ?_ ?_ hl ?_
  · intro x hx
    let v := (1:A) ⊗ₜ[ℝ] (⟨x,hx⟩ : N)
    refine ⟨Q.σ v,LinearMap.mem_range_self _ _,?_⟩
    have hh := Q.lift v
    change Q.σ v - D.incl.baseChange A v ∈ _ at hh
    rw [hi] at hh
    exact hh
  · intro x hx
    rw [he,LinearMap.sub_apply,one_apply_eq_self]
    exact (LinearMap.range Q.σ).sub_mem (hS x hx) hx
  rintro _ ⟨x,rfl⟩
  exact hz x

theorem Readout.difference (q : Readout Q) (hi : D.incl = N.subtype)
    (h : realDifference N i)
    (hS : ∀ x ∈ LinearMap.range Q.σ, shiftA A Y i x ∈ LinearMap.range Q.σ)
    (hl : let _ := localTopology Y; ScalarRead q.L) :
    ∃ k : ℕ, ∀ f, q.L (((shiftA A Y i-1)^k) f) = 0 :=
  Q.difference hi h hS hl q.Lσ

end UniqueCFT.Report.Null
end
