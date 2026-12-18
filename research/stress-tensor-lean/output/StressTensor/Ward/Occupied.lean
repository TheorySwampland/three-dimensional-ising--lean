module

public import StressTensor.Ward.Removal

/-! A cell may meet the observation box while its center lies just
outside it. Re-anchoring only needs one observed point in the cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D
open StressTensor.Affine (Label label center origin centers visible rowSite Row)
open UniqueCFT.Report.Response.Block (owner siteIndex)
open UniqueCFT.Observation (averageIncrement_apply cellIncrement)

variable {ν : CriticalState} {D : Finset Site} {s : ℕ} {o : Site} {m : ℕ}

theorem occupied (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) :
    ∃ i ∈ D, owner s (i - center D s o j) = 0 := by
  obtain ⟨i,hi,he⟩ := (Affine.mem_centers hs ho).mp j.property
  exact ⟨i,hi,by rw [center,Affine.owner_sub hs,he,sub_self]⟩

def moveLabel (hs : 0 < s) (ho : o ∈ D) (j : Label D s o) :
    Label D s o ≃ Label D s (center D s o j) :=
  Equiv.subtypeEquiv (Equiv.subRight j.val) (by
    intro k
    have he {l : Site} : l ∈ centers D s (center D s o j) ↔
        ∃ i ∈ D, owner s (i - center D s o j) = l := by
      simp only [centers,Finset.mem_insert,Finset.mem_image,or_iff_right_iff_imp]
      rintro rfl
      exact occupied hs ho j
    rw [Affine.mem_centers hs ho, he]
    simp only [center,Affine.owner_sub hs,show (Equiv.subRight j.val) k = k - j.val from rfl,
      sub_left_inj])

theorem move_fluctuation (ν : CriticalState) (hs : 0 < s) (ho : o ∈ D)
    (j : Label D s o) (b : Site → ℝ) (U : Variation) (σ : SpinConfiguration) (w : Noise D) :
    fluctuation ν D b U.1 U.2 (label D s o) j σ w =
      fluctuation ν D b U.1 U.2 (label D s (center D s o j)) (origin D s (center D s o j)) σ w := by
  have h : Affine.Covariance ν D D b b U.1 U.1 U.2 U.2 id (LinearIsometryEquiv.refl ℝ _) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hi : moveLabel hs ho j j = origin D s (center D s o j) := Subtype.ext (sub_self j.val)
  have hj (x : ↥D) : moveLabel hs ho j (label D s o x) = label D s (center D s o j) x :=
    Subtype.ext (Affine.owner_sub hs x.val o j.val).symm
  rw [← hi]
  refine fluctuation_covariant h _ _ _ ?_ j σ w
  intro S x
  have he : visible D (label D s (center D s o j)) (S.map (moveLabel hs ho j).toEmbedding) =
      visible D (label D s o) S := by
    ext i
    simp only [visible, Finset.mem_filter, Finset.mem_univ, true_and, ← hj]
    simp
  rw [he]
  rfl

theorem occupied_image (hs : 0 < s) {i : Site} (hi : i ∈ D) (he : owner s (i-o) = 0) :
    o ∈ Finset.univ.image (rowSite D s) := by
  obtain ⟨⟨j,k⟩, e⟩ := (siteIndex hs).symm.surjective o
  change k.val + s • j = o at e
  rw [← e, Affine.owner_sub hs, sub_eq_zero] at he
  have hl : j ∈ centers D s k.val :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,he⟩)
  exact Finset.mem_image.mpr ⟨⟨k,⟨j,hl⟩⟩, Finset.mem_univ _,e⟩

theorem unoccupied_zero (ν : CriticalState) (hs : 0 < s)
    (ho : o ∉ Finset.univ.image (rowSite D s)) (U : Variation) (v : Fin m → Site → ℝ) :
    anchored ν (Finset.Subset.refl D) s o U v = 0 := by
  have he (i : ↥D) : label D s o i ≠ origin D s o :=
    fun h => ho (occupied_image hs i.property (congrArg Subtype.val h))
  have hv (S : Finset (Label D s o)) :
      visible D (label D s o) (insert (origin D s o) S) = visible D (label D s o) S := by
    ext i
    simp [visible,he i]
  simp only [anchored,truncated,fluctuation,reveal_eq,Affine.uncentered,averageIncrement_apply,
    Fintype.expect_eq_sum_div_card,cellIncrement,Pi.sub_apply,hv,sub_self,Finset.sum_const_zero,
    zero_div,integral_zero,zero_mul]

end StressTensor.Ward
end
