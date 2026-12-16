module

public import UniqueCFT.Entropy.MatrixTriangle
public import UniqueCFT.Entropy.StateTrace
public import UniqueCFT.Entropy.StateSymmetry
public import UniqueCFT.Entropy.Submodular

/-!
# Entropy of finite regions in a binary random field

Split the union into the left difference, the intersection, and the right
difference. Partial trace consistency identifies the four matrices in
strong subadditivity with the density matrices of the four regions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Matrix MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))

/-- Region entropy in the limiting square-root state of the original field. -/
def regionEntropy (s : Finset ι) : ℝ := entropy (localState ν s)

theorem regionEntropy_nonneg (s : Finset ι) : 0 ≤ regionEntropy ν s :=
  entropy_nonneg (localState_posSemidef ν s) (localState_trace ν s)

theorem regionEntropy_le (s : Finset ι) : regionEntropy ν s ≤ s.card * Real.log 2 := by
  have h := entropy_le_log_card (localState_posSemidef ν s) (localState_trace ν s)
  simpa only [regionEntropy, Pattern, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] using h

@[simp] theorem regionEntropy_empty : regionEntropy ν ∅ = 0 :=
  le_antisymm (by simpa using regionEntropy_le ν ∅) (regionEntropy_nonneg ν ∅)

theorem regionEntropy_translation [AddGroup ι]
    (h : ∀ v, CylinderInvariant ν (Equiv.addRight v)) :
    TranslationInvariant (regionEntropy ν) := by
  intro v s
  have he : s.image (fun i => i + v) = s.map (Equiv.addRight v).toEmbedding :=
    (Finset.map_eq_image (Equiv.addRight v).toEmbedding s).symm
  rw [he, regionEntropy, (h v).localState_reindex, entropy_reindex, regionEntropy]

theorem regionEntropy_abs_sub
    {s t u : Finset ι} (hd : Disjoint s t) (hu : s ∪ t = u) :
    |regionEntropy ν u - regionEntropy ν s| ≤ regionEntropy ν t := by
  let e := split hd hu
  let M := Matrix.reindex e e (localState ν u)
  have h : M.PosSemidef := (localState_posSemidef ν u).submatrix e.symm
  have ht : M.trace = 1 := by
    rw [← trace_traceRight, show traceRight M = _ from traceRight_localState ν hd hu,
      localState_trace]
  have hp := entropy_triangle h ht
  unfold M e at hp
  rw [traceRight_localState, traceLeft_localState, entropy_reindex] at hp
  exact hp

theorem regionEntropy_siteBound :
    SiteBound (regionEntropy ν) (Real.log 2) := by
  intro i s
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, sub_self, abs_zero]
    exact Real.log_nonneg (by norm_num)
  refine (regionEntropy_abs_sub ν (Finset.disjoint_singleton_right.mpr hi)
    (show s ∪ {i} = insert i s by simp)).trans ?_
  simpa using regionEntropy_le ν {i}

private theorem traceLeft_reindex_right {α β γ : Type*} [Fintype α]
    (M : Matrix (α × β) (α × β) ℝ) (e : β ≃ γ) :
    traceLeft (Matrix.reindex ((Equiv.refl α).prodCongr e)
      ((Equiv.refl α).prodCongr e) M) = Matrix.reindex e e (traceLeft M) := rfl

private theorem traceRight_reindex_left {α β γ : Type*} [Fintype β]
    (M : Matrix (α × β) (α × β) ℝ) (e : α ≃ γ) :
    traceRight (Matrix.reindex (e.prodCongr (Equiv.refl β))
      (e.prodCongr (Equiv.refl β)) M) = Matrix.reindex e e (traceRight M) := rfl

private theorem reindex_twice {α β γ : Type*} (e : α ≃ β) (f : β ≃ γ)
    (M : Matrix α α ℝ) :
    Matrix.reindex f f (Matrix.reindex e e M) = Matrix.reindex (e.trans f) (e.trans f) M :=
  rfl

/-- Apply matrix strong subadditivity with the intersection as the
conditioning system. No disjointness of the original regions is needed. -/
theorem regionEntropy_submodular :
    Submodular (regionEntropy ν) := by
  intro A B
  let X := A \ B
  let Y := A ∩ B
  let Z := B \ A
  have hXB : Disjoint X B := disjoint_sdiff_self_left
  have hAZ : Disjoint A Z := disjoint_sdiff_self_right
  have hXY : Disjoint X Y := hXB.mono_right Finset.inter_subset_right
  have hYZ : Disjoint Y Z := hAZ.mono_left Finset.inter_subset_left
  have hXY' : X ∪ Y = A := Finset.sdiff_union_inter A B
  have hYZ' : Y ∪ Z = B := by
    rw [Finset.union_comm, show Y = B ∩ A from Finset.inter_comm _ _]
    exact Finset.sdiff_union_inter B A
  have hXB' : X ∪ B = A ∪ B := by
    rw [Finset.union_comm, Finset.union_comm A]
    exact Finset.union_sdiff_self_eq_union
  have hAZ' : A ∪ Z = A ∪ B := Finset.union_sdiff_self_eq_union
  let e := (split hXB hXB').trans ((Equiv.refl _).prodCongr (split hYZ hYZ'))
  let f := (split hAZ hAZ').trans ((split hXY hXY').prodCongr (Equiv.refl _))
  let a := (Equiv.prodAssoc (Pattern X) (Pattern Y) (Pattern Z)).symm
  have hef : e.trans a = f := Equiv.ext (fun _ => rfl)
  let M := Matrix.reindex e e (localState ν (A ∪ B))
  have h : M.PosSemidef := (localState_posSemidef ν _).submatrix e.symm
  have hR : traceLeft M = Matrix.reindex (split hYZ hYZ') (split hYZ hYZ') (localState ν B) := by
    unfold M e
    rw [← reindex_twice, traceLeft_reindex_right, traceLeft_localState]
  have hL : traceRight (Matrix.reindex a a M) =
      Matrix.reindex (split hXY hXY') (split hXY hXY') (localState ν A) := by
    unfold M
    rw [reindex_twice, hef]
    unfold f
    rw [← reindex_twice, traceRight_reindex_left, traceRight_localState]
  have hp := strong_subadditivity h
  rw [hL, hR, traceRight_localState, entropy_reindex, entropy_reindex] at hp
  rw [entropy_reindex, add_comm] at hp
  exact hp

end UniqueCFT.Entropy
end
