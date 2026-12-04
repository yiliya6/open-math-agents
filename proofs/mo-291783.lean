import OMAStatements.S_mo_291783

-- Problem: Limiting halves of a connected space
-- Credit: @yiliya6

open Set Filter Topology

namespace MO291783

open OMA.S_mo_291783

private noncomputable def g (t : ℝ) : ℝ × ℝ :=
  (t⁻¹, Real.cos (2 * Real.pi * t))

private def C : Set (ℝ × ℝ) := g '' Ioi 0

private def D : Set (ℝ × ℝ) := {z | z.1 = 0 ∧ 1 ≤ z.2}

private abbrev X := ↥(C ∪ D)

private theorem gcos (n : ℕ) :
    Real.cos (2 * Real.pi * ((n : ℝ) + 1 / 2)) = -1 := by
  rw [show 2 * Real.pi * ((n : ℝ) + 1 / 2) =
    (n : ℝ) * (2 * Real.pi) + Real.pi by ring]
  exact Real.cos_nat_mul_two_pi_add_pi n

private theorem C_conn : IsConnected C := by
  apply (isConnected_Ioi (a := (0 : ℝ))).image
  refine (continuousOn_id.inv₀ ?_).prodMk (Real.continuous_cos.comp (by fun_prop)).continuousOn
  intro t ht
  exact ne_of_gt ht

private theorem D_conn : IsConnected D := by
  have he : D = (fun y : ℝ => (0, y)) '' Ici 1 := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨rfl, hy⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y', hy', h⟩
      cases h
      exact ⟨rfl, hy'⟩
  rw [he]
  exact (isConnected_Ici (a := (1 : ℝ))).image _ (by fun_prop)

private theorem tip : ((0, 1) : ℝ × ℝ) ∈ closure C := by
  let seq (n : ℕ) : ℝ × ℝ := (((n : ℝ) + 1)⁻¹, 1)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hseq : Tendsto seq atTop (𝓝 (0, 1)) :=
    (tendsto_inv_atTop_zero.comp ht).prodMk_nhds tendsto_const_nhds
  apply mem_closure_of_tendsto hseq
  apply Eventually.of_forall
  intro n
  refine ⟨(n : ℝ) + 1, by change (0 : ℝ) < (n : ℝ) + 1; positivity, ?_⟩
  dsimp [g, seq]
  congr 1
  rw [show 2 * Real.pi * ((n : ℝ) + 1) = (((n+1 : ℕ) : ℝ)) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_nat_mul_two_pi (n+1)

private theorem X_conn : ConnectedSpace X := by
  have h1 : IsConnected (C ∪ {((0, 1) : ℝ × ℝ)}) :=
    C_conn.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr tip))
  have h2 : IsConnected ((C ∪ {((0, 1) : ℝ × ℝ)}) ∪ D) :=
    h1.union ⟨(0, 1), Or.inr rfl, ⟨rfl, le_rfl⟩⟩ D_conn
  have h3 : {((0, 1) : ℝ × ℝ)} ⊆ D := singleton_subset_iff.mpr ⟨rfl, le_rfl⟩
  rw [union_assoc, union_eq_right.mpr h3] at h2
  exact Subtype.connectedSpace h2

private def U : Set X := {p | p.val.2 < 0 ∨ 2 < p.val.2}

private theorem U_open : IsOpen U :=
  (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).union
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))

private theorem Ucl {p : X} (h : p ∈ closure U) : p.val.2 ≤ 0 ∨ 2 ≤ p.val.2 := by
  let S : Set X := {q | q.val.2 ≤ 0 ∨ 2 ≤ q.val.2}
  have hc : IsClosed S :=
    (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val))
  exact (closure_minimal (fun _ h' => h'.imp le_of_lt le_of_lt) hc) h

private noncomputable def F (z : layers U) : ℝ :=
  (1 + z.val.1 / 2) * z.val.2.val.1 - z.val.1 - max (z.val.2.val.2 - 1) 0

private theorem F_cont : Continuous F := by
  unfold F
  fun_prop

private theorem F_ne (z : layers U) : F z ≠ 0 := by
  rcases z with ⟨⟨s, ⟨⟨x,y⟩, hp⟩⟩, hz⟩
  change (s = 0 ∧ (⟨(x,y),hp⟩ : X) ∈ closure U) ∨
    ((∃ k : ℕ, s = ((k : ℝ) + 1)⁻¹) ∧ (⟨(x,y),hp⟩ : X) ∉ U) at hz
  change (1 + s/2) * x - s - max (y-1) 0 ≠ 0
  rcases hp with hc | hd
  · obtain ⟨t, ht, hxy⟩ := hc
    have htp : 0 < t := ht
    have hx : x = t⁻¹ := (congrArg Prod.fst hxy).symm
    have hy : y = Real.cos (2 * Real.pi * t) := (congrArg Prod.snd hxy).symm
    have hym : max (y - 1) 0 = 0 := max_eq_right (by linarith [Real.cos_le_one (2 * Real.pi * t)])
    rw [hx, hym, sub_zero]
    rcases hz with ⟨rfl, _⟩ | ⟨⟨n, rfl⟩, hnot⟩
    · simpa using inv_ne_zero (ne_of_gt htp)
    · intro he
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have he' : t = (n : ℝ) + 1 + 1/2 := by
        field_simp [ne_of_gt hn, ne_of_gt htp] at he
        linarith
      apply hnot
      left
      change y < 0
      rw [hy, he', show (n : ℝ) + 1 = ((n+1 : ℕ) : ℝ) by push_cast; rfl, gcos]
      norm_num
  · have hx : x = 0 := hd.1
    have hy : 1 ≤ y := hd.2
    rw [hx]
    rcases hz with ⟨rfl, hu⟩ | ⟨⟨n,rfl⟩, _⟩
    · have h2 : 2 ≤ y := (Ucl hu).resolve_left (by linarith)
      have hmax : max (y - 1) 0 = y - 1 := max_eq_left (by linarith)
      rw [hmax]
      simp only [mul_zero, sub_zero, zero_sub]
      intro he
      linarith
    · have hs : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hm : 0 ≤ max (y - 1) 0 := le_max_right _ _
      intro he
      simp only [mul_zero] at he
      linarith

private def A : Set (layers U) := {z | 0 < F z}

private theorem A_clopen : IsClopen A := by
  have hA : A = {z | 0 ≤ F z} := by
    ext z
    change 0 < F z ↔ 0 ≤ F z
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm (F_ne z))⟩
  exact ⟨hA ▸ isClosed_le continuous_const F_cont, isOpen_lt continuous_const F_cont⟩

private noncomputable def p : X := ⟨g (1 / 2), Or.inl ⟨1/2, by norm_num, rfl⟩⟩
private def q : X := ⟨(0, 3), Or.inr ⟨rfl, by norm_num⟩⟩

private theorem p_in : p ∈ U := by
  change Real.cos (2 * Real.pi * (1 / 2)) < 0 ∨ _
  left
  have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by simpa using gcos 0
  rw [hcos]
  norm_num

private theorem q_in : q ∈ U := by
  right
  change (2 : ℝ) < 3
  norm_num

private noncomputable def zP : layers U := ⟨(0,p), Or.inl ⟨rfl, subset_closure p_in⟩⟩
private def zQ : layers U := ⟨(0,q), Or.inl ⟨rfl, subset_closure q_in⟩⟩

private theorem zP_pos : zP ∈ A := by
  have hcos : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by simpa using gcos 0
  change 0 < (1 + 0/2) * (1/2 : ℝ)⁻¹ - 0 - max (Real.cos (2 * Real.pi * (1/2)) - 1) 0
  rw [hcos]
  norm_num [max_def]

private theorem zQ_neg : zQ ∉ A := by
  change ¬ (0 < (1 + 0/2) * 0 - 0 - max ((3 : ℝ) - 1) 0)
  norm_num [max_def]

private theorem verifiedCounterexample : type_of% @OMA.S_mo_291783.main := by
  intro h
  letI : ConnectedSpace X := X_conn
  have hall := h X U U_open A A_clopen ⟨zP, zP_pos, rfl⟩
  exact zQ_neg (hall (show zQ ∈ base U from rfl))

end MO291783

theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  exact MO291783.verifiedCounterexample
