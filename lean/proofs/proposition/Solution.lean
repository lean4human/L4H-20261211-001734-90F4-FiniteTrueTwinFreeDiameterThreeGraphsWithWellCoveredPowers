import Target

private def c7Adj (a b : Fin 7) : Prop :=
  (a.val + 1) % 7 = b.val ∨ (b.val + 1) % 7 = a.val

private instance : DecidableRel c7Adj := fun a b => by
  unfold c7Adj
  infer_instance

private def c7Dist (a b : Fin 7) : ℕ :=
  min ((a.val + 7 - b.val) % 7) ((b.val + 7 - a.val) % 7)

private lemma c7Adj_symm {a b : Fin 7} (h : c7Adj a b) : c7Adj b a :=
  h.symm

private lemma c7Adj_irrefl (a : Fin 7) : ¬ c7Adj a a := by
  decide +revert

private lemma c7Dist_self (a : Fin 7) : c7Dist a a = 0 := by
  decide +revert

private lemma c7Dist_triangle (a b c : Fin 7) (h : c7Adj a b) :
    c7Dist a c ≤ 1 + c7Dist b c := by
  decide +revert

private lemma c7Dist_le_three (a b : Fin 7) : c7Dist a b ≤ 3 := by
  decide +revert

private lemma c7_exists_adj (a : Fin 7) : ∃ b : Fin 7, c7Adj a b := by
  decide +revert

private lemma c7_dist_one_adj (a b : Fin 7) (h : c7Dist a b = 1) : c7Adj a b := by
  decide +revert

private lemma c7_dist_two_path (a b : Fin 7) (h : c7Dist a b = 2) :
    ∃ r : Fin 7, c7Adj a r ∧ c7Adj r b := by
  decide +revert

private lemma c7_dist_three_path (a b : Fin 7) (h : c7Dist a b = 3) :
    ∃ r₁ r₂ : Fin 7, c7Adj a r₁ ∧ c7Adj r₁ r₂ ∧ c7Adj r₂ b := by
  decide +revert

private lemma c7_no_true_twin (a b : Fin 7) (h : c7Adj a b) :
    ∃ c : Fin 7, c7Adj a c ∧ c ≠ b ∧ ¬ c7Adj b c := by
  decide +revert

private lemma c7_maxIndep_bool (b0 b1 b2 b3 b4 b5 b6 : Bool)
    (h01 : !(b0 && b1)) (h12 : !(b1 && b2)) (h23 : !(b2 && b3))
    (h34 : !(b3 && b4)) (h45 : !(b4 && b5)) (h56 : !(b5 && b6)) (h60 : !(b6 && b0))
    (m0 : b0 || b6 || b1) (m1 : b1 || b0 || b2) (m2 : b2 || b1 || b3)
    (m3 : b3 || b2 || b4) (m4 : b4 || b3 || b5) (m5 : b5 || b4 || b6) (m6 : b6 || b5 || b0) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp_all

private lemma c7_sq_maxIndep_bool (b0 b1 b2 b3 b4 b5 b6 : Bool)
    (h01 : !(b0 && b1)) (h12 : !(b1 && b2)) (h23 : !(b2 && b3))
    (h34 : !(b3 && b4)) (h45 : !(b4 && b5)) (h56 : !(b5 && b6)) (h60 : !(b6 && b0))
    (h02 : !(b0 && b2)) (h13 : !(b1 && b3)) (h24 : !(b2 && b4))
    (h35 : !(b3 && b5)) (h46 : !(b4 && b6)) (h50 : !(b5 && b0)) (h61 : !(b6 && b1))
    (m0 : b0 || b5 || b6 || b1 || b2) (m1 : b1 || b6 || b0 || b2 || b3)
    (m2 : b2 || b0 || b1 || b3 || b4) (m3 : b3 || b1 || b2 || b4 || b5)
    (m4 : b4 || b2 || b3 || b5 || b6) (m5 : b5 || b3 || b4 || b6 || b0)
    (m6 : b6 || b4 || b5 || b0 || b1) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp_all

private lemma fin7_card_eq_sum (S : Finset (Fin 7)) :
    S.card =
      (decide ((0 : Fin 7) ∈ S)).toNat + (decide ((1 : Fin 7) ∈ S)).toNat +
      (decide ((2 : Fin 7) ∈ S)).toNat + (decide ((3 : Fin 7) ∈ S)).toNat +
      (decide ((4 : Fin 7) ∈ S)).toNat + (decide ((5 : Fin 7) ∈ S)).toNat +
      (decide ((6 : Fin 7) ∈ S)).toNat := by
  have h1 : S.card = ∑ r ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)), (decide (r ∈ S)).toNat := by
    have huniv : ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = Finset.univ := by decide
    rw [huniv]
    have hto : ∀ r : Fin 7, (decide (r ∈ S)).toNat = if r ∈ S then 1 else 0 := by
      intro r
      by_cases hr : r ∈ S <;> simp [hr]
    simp_rw [hto]
    simp [Finset.sum_ite_mem]
  rw [h1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

private lemma c7_maxIndep_card (S : Finset (Fin 7))
    (h1 : ∀ a ∈ S, ∀ b ∈ S, ¬ c7Adj a b)
    (h2 : ∀ r : Fin 7, r ∉ S → ∃ a ∈ S, c7Adj r a) :
    S.card = 3 := by
  have hp : ∀ a b : Fin 7, c7Adj a b → !(decide (a ∈ S) && decide (b ∈ S)) := by
    intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
    exact h1 a ha b hb hab
  have hm : ∀ r p q : Fin 7, (∀ a : Fin 7, c7Adj r a → a = p ∨ a = q) →
      (decide (r ∈ S) || decide (p ∈ S) || decide (q ∈ S)) = true := by
    intro r p q hnbr
    by_cases hr : r ∈ S
    · simp [hr]
    · obtain ⟨a, haS, hra⟩ := h2 r hr
      rcases hnbr a hra with rfl | rfl <;> simp [haS]
  rw [fin7_card_eq_sum]
  exact c7_maxIndep_bool _ _ _ _ _ _ _
    (hp 0 1 (by decide)) (hp 1 2 (by decide)) (hp 2 3 (by decide))
    (hp 3 4 (by decide)) (hp 4 5 (by decide)) (hp 5 6 (by decide)) (hp 6 0 (by decide))
    (hm 0 6 1 (by decide)) (hm 1 0 2 (by decide)) (hm 2 1 3 (by decide))
    (hm 3 2 4 (by decide)) (hm 4 3 5 (by decide)) (hm 5 4 6 (by decide)) (hm 6 5 0 (by decide))

private lemma c7_sq_maxIndep_card (S : Finset (Fin 7))
    (h1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ c7Dist a b ≤ 2)
    (h2 : ∀ r : Fin 7, r ∉ S → ∃ a ∈ S, c7Dist r a ≤ 2) :
    S.card = 2 := by
  have hp : ∀ a b : Fin 7, a ≠ b → c7Dist a b ≤ 2 → !(decide (a ∈ S) && decide (b ∈ S)) := by
    intro a b hab hd
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
    exact h1 a ha b hb hab hd
  have hm : ∀ r p1 p2 p3 p4 : Fin 7,
      (∀ a : Fin 7, c7Dist r a ≤ 2 → a = r ∨ a = p1 ∨ a = p2 ∨ a = p3 ∨ a = p4) →
      (decide (r ∈ S) || decide (p1 ∈ S) || decide (p2 ∈ S) || decide (p3 ∈ S) || decide (p4 ∈ S)) = true := by
    intro r p1 p2 p3 p4 hnbr
    by_cases hr : r ∈ S
    · simp [hr]
    · obtain ⟨a, haS, hra⟩ := h2 r hr
      rcases hnbr a hra with rfl | rfl | rfl | rfl | rfl <;> simp [haS]
  rw [fin7_card_eq_sum]
  exact c7_sq_maxIndep_bool _ _ _ _ _ _ _
    (hp 0 1 (by decide) (by decide)) (hp 1 2 (by decide) (by decide))
    (hp 2 3 (by decide) (by decide)) (hp 3 4 (by decide) (by decide))
    (hp 4 5 (by decide) (by decide)) (hp 5 6 (by decide) (by decide))
    (hp 6 0 (by decide) (by decide)) (hp 0 2 (by decide) (by decide))
    (hp 1 3 (by decide) (by decide)) (hp 2 4 (by decide) (by decide))
    (hp 3 5 (by decide) (by decide)) (hp 4 6 (by decide) (by decide))
    (hp 5 0 (by decide) (by decide)) (hp 6 1 (by decide) (by decide))
    (hm 0 5 6 1 2 (by decide)) (hm 1 6 0 2 3 (by decide)) (hm 2 0 1 3 4 (by decide))
    (hm 3 1 2 4 5 (by decide)) (hm 4 2 3 5 6 (by decide)) (hm 5 3 4 6 0 (by decide))
    (hm 6 4 5 0 1 (by decide))

private def blob {m : ℕ} (u : Fin (7 * m)) : Fin 7 :=
  ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩

private def copyIdx {m : ℕ} (u : Fin (7 * m)) : Fin m :=
  ⟨u.val / 7, Nat.div_lt_of_lt_mul (by omega)⟩

private def mkV {m : ℕ} (r : Fin 7) (c : Fin m) : Fin (7 * m) :=
  ⟨7 * c.val + r.val, by omega⟩

private lemma blob_mkV {m : ℕ} (r : Fin 7) (c : Fin m) : blob (mkV r c) = r := by
  ext
  simp [blob, mkV]

private lemma copyIdx_mkV {m : ℕ} (r : Fin 7) (c : Fin m) : copyIdx (mkV r c) = c := by
  ext
  simp [copyIdx, mkV]
  omega

private lemma mkV_blob_copyIdx {m : ℕ} (u : Fin (7 * m)) : mkV (blob u) (copyIdx u) = u := by
  ext
  simp [blob, copyIdx, mkV]
  omega

private def blowupC7 (m : ℕ) : SimpleGraph (Fin (7 * m)) where
  Adj u v := c7Adj (blob u) (blob v)
  symm := ⟨fun _ _ h => c7Adj_symm h⟩
  loopless := ⟨fun u => c7Adj_irrefl (blob u)⟩

private lemma c7Dist_le_walk_length {m : ℕ} {u v : Fin (7 * m)}
    (p : (blowupC7 m).Walk u v) : c7Dist (blob u) (blob v) ≤ p.length := by
  induction p with
  | nil => simp [c7Dist_self]
  | @cons u' v' w' h p ih =>
    have htri := c7Dist_triangle (blob u') (blob v') (blob w') h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma blowupC7_edist_le_two_of_c7Dist_le_two {m : ℕ} (hm : 0 < m)
    (u v : Fin (7 * m)) (h : c7Dist (blob u) (blob v) ≤ 2) :
    (blowupC7 m).edist u v ≤ 2 := by
  have hd : c7Dist (blob u) (blob v) = 0 ∨ c7Dist (blob u) (blob v) = 1 ∨ c7Dist (blob u) (blob v) = 2 := by
    omega
  rcases hd with h0 | h1 | h2
  · obtain ⟨r, hr⟩ := c7_exists_adj (blob u)
    have hbv : blob u = blob v := by
      have : ∀ a b : Fin 7, c7Dist a b = 0 → a = b := by decide
      exact this _ _ h0
    let w : Fin (7 * m) := mkV r ⟨0, hm⟩
    have h1 : (blowupC7 m).Adj u w := by simpa [blowupC7, w, blob_mkV] using hr
    have h2 : (blowupC7 m).Adj w v := by
      have : c7Adj r (blob v) := hbv ▸ c7Adj_symm hr
      simpa [blowupC7, w, blob_mkV] using this
    let p : (blowupC7 m).Walk u v := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
    exact le_trans (SimpleGraph.edist_le p) (by simp [p])
  · have hadj : (blowupC7 m).Adj u v := c7_dist_one_adj _ _ h1
    let p : (blowupC7 m).Walk u v := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    exact le_trans (SimpleGraph.edist_le p) (by simp [p])
  · obtain ⟨r, hr1, hr2⟩ := c7_dist_two_path _ _ h2
    let w : Fin (7 * m) := mkV r ⟨0, hm⟩
    have h1 : (blowupC7 m).Adj u w := by simpa [blowupC7, w, blob_mkV] using hr1
    have h2 : (blowupC7 m).Adj w v := by simpa [blowupC7, w, blob_mkV] using hr2
    let p : (blowupC7 m).Walk u v := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
    exact le_trans (SimpleGraph.edist_le p) (by simp [p])

private lemma blowupC7_edist_le_three {m : ℕ} (hm : 0 < m) (u v : Fin (7 * m)) :
    (blowupC7 m).edist u v ≤ 3 := by
  by_cases h2 : c7Dist (blob u) (blob v) ≤ 2
  · exact le_trans (blowupC7_edist_le_two_of_c7Dist_le_two hm u v h2) (by decide)
  · have h3 : c7Dist (blob u) (blob v) = 3 := by
      have := c7Dist_le_three (blob u) (blob v)
      omega
    obtain ⟨r₁, r₂, ha, hb, hc⟩ := c7_dist_three_path _ _ h3
    let w₁ : Fin (7 * m) := mkV r₁ ⟨0, hm⟩
    let w₂ : Fin (7 * m) := mkV r₂ ⟨0, hm⟩
    have h1 : (blowupC7 m).Adj u w₁ := by simpa [blowupC7, w₁, blob_mkV] using ha
    have h2 : (blowupC7 m).Adj w₁ w₂ := by simpa [blowupC7, w₁, w₂, blob_mkV] using hb
    have h3' : (blowupC7 m).Adj w₂ v := by simpa [blowupC7, w₂, blob_mkV] using hc
    let p : (blowupC7 m).Walk u v :=
      SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3' SimpleGraph.Walk.nil))
    exact le_trans (SimpleGraph.edist_le p) (by simp [p])

private lemma blowupC7_connected {m : ℕ} (hm : 0 < m) : (blowupC7 m).Connected := by
  have : Nonempty (Fin (7 * m)) := ⟨mkV 0 ⟨0, hm⟩⟩
  refine SimpleGraph.connected_of_ediam_ne_top ?_
  have hle : (blowupC7 m).ediam ≤ 3 :=
    SimpleGraph.ediam_le_of_edist_le (blowupC7_edist_le_three hm)
  exact ne_top_of_le_ne_top (by decide) hle

private lemma blowupC7_c7Dist_le_dist {m : ℕ} (hm : 0 < m) (u v : Fin (7 * m)) :
    c7Dist (blob u) (blob v) ≤ (blowupC7 m).dist u v := by
  obtain ⟨p, hp⟩ := ((blowupC7_connected hm) u v).exists_walk_length_eq_dist
  exact hp ▸ c7Dist_le_walk_length p

private lemma blowupC7_dist_le_three {m : ℕ} (hm : 0 < m) (u v : Fin (7 * m)) :
    (blowupC7 m).dist u v ≤ 3 := by
  have hed : (blowupC7 m).edist u v ≤ 3 := blowupC7_edist_le_three hm u v
  exact ENat.toNat_le_of_le_natCast hed

private lemma blowupC7_diam {m : ℕ} (hm : 0 < m) : (blowupC7 m).diam = 3 := by
  have hle : (blowupC7 m).ediam ≤ 3 :=
    SimpleGraph.ediam_le_of_edist_le (blowupC7_edist_le_three hm)
  have hne : (blowupC7 m).ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
  have hupper : (blowupC7 m).diam ≤ 3 := ENat.toNat_le_of_le_natCast hle
  let u₀ : Fin (7 * m) := mkV ⟨0, by decide⟩ ⟨0, hm⟩
  let v₀ : Fin (7 * m) := mkV ⟨3, by decide⟩ ⟨0, hm⟩
  have hlower : 3 ≤ (blowupC7 m).dist u₀ v₀ := by
    have h := blowupC7_c7Dist_le_dist hm u₀ v₀
    have hc : c7Dist (blob u₀) (blob v₀) = 3 := by
      simp [u₀, v₀, blob_mkV]
      decide
    omega
  have hdiam_ge : (blowupC7 m).dist u₀ v₀ ≤ (blowupC7 m).diam :=
    SimpleGraph.dist_le_diam hne
  omega

private lemma blowupC7_dist_le_one_iff {m : ℕ} (hm : 0 < m) (u v : Fin (7 * m)) (hne : u ≠ v) :
    (blowupC7 m).dist u v ≤ 1 ↔ c7Adj (blob u) (blob v) := by
  constructor
  · intro h
    have hpos : 0 < (blowupC7 m).dist u v :=
      (blowupC7_connected hm).pos_dist_of_ne hne
    have h1 : (blowupC7 m).dist u v = 1 := by omega
    obtain ⟨p, hp⟩ := ((blowupC7_connected hm) u v).exists_walk_length_eq_dist
    rw [h1] at hp
    cases p with
    | nil => simp at hp
    | cons hadj p' =>
      cases p' with
      | nil => exact hadj
      | cons _ _ => simp at hp
  · intro hadj
    let p : (blowupC7 m).Walk u v := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    exact SimpleGraph.dist_le p

private lemma blowupC7_dist_le_two_iff {m : ℕ} (hm : 0 < m) (u v : Fin (7 * m)) :
    (blowupC7 m).dist u v ≤ 2 ↔ c7Dist (blob u) (blob v) ≤ 2 := by
  constructor
  · intro h
    exact le_trans (blowupC7_c7Dist_le_dist hm u v) h
  · intro h
    exact ENat.toNat_le_of_le_natCast (blowupC7_edist_le_two_of_c7Dist_le_two hm u v h)

private lemma blowupC7_noTrueTwins {m : ℕ} (hm : 0 < m) :
    ∀ u v : Fin (7 * m), (blowupC7 m).Adj u v →
      ¬ (∀ w : Fin (7 * m), (w = u ∨ (blowupC7 m).Adj u w) ↔ (w = v ∨ (blowupC7 m).Adj v w)) := by
  intro u v huv heq
  obtain ⟨c, hac, hcb, hnbc⟩ := c7_no_true_twin (blob u) (blob v) huv
  let w : Fin (7 * m) := mkV c ⟨0, hm⟩
  have hwu : w = u ∨ (blowupC7 m).Adj u w := Or.inr (by simpa [blowupC7, w, blob_mkV] using hac)
  rcases (heq w).mp hwu with hwv | hvw
  · have : c = blob v := by simpa [w, blob_mkV] using congrArg blob hwv
    exact hcb this
  · have : c7Adj (blob v) c := by simpa [blowupC7, w, blob_mkV] using hvw
    exact hnbc this

private lemma blowupC7_d1_card {m : ℕ} (hm : 0 < m) (I : Finset (Fin (7 * m)))
    (hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ (u ≠ v ∧ (blowupC7 m).dist u v ≤ 1))
    (hmax : ∀ v ∉ I, ∃ u ∈ I, v ≠ u ∧ (blowupC7 m).dist v u ≤ 1) :
    I.card = 3 * m := by
  let S : Finset (Fin 7) := I.image blob
  have hind' : ∀ u ∈ I, ∀ v ∈ I, ¬ c7Adj (blob u) (blob v) := by
    intro u hu v hv hadj
    have hne : u ≠ v := fun h => c7Adj_irrefl (blob u) (h ▸ hadj)
    exact hind u hu v hv hne ⟨hne, (blowupC7_dist_le_one_iff hm u v hne).mpr hadj⟩
  have hfull : ∀ u : Fin (7 * m), u ∈ I ↔ blob u ∈ S := by
    intro u
    constructor
    · intro hu
      exact Finset.mem_image_of_mem blob hu
    · intro hbu
      by_contra hu
      obtain ⟨w, hw, hbw⟩ := Finset.mem_image.mp hbu
      obtain ⟨v, hv, hne, hdist⟩ := hmax u hu
      have hadj : c7Adj (blob u) (blob v) := (blowupC7_dist_le_one_iff hm u v hne).mp hdist
      rw [← hbw] at hadj
      exact hind' w hw v hv hadj
  have hS1 : ∀ a ∈ S, ∀ b ∈ S, ¬ c7Adj a b := by
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hind' u hu v hv
  have hS2 : ∀ r : Fin 7, r ∉ S → ∃ a ∈ S, c7Adj r a := by
    intro r hr
    let v : Fin (7 * m) := mkV r ⟨0, hm⟩
    have hv : v ∉ I := by
      intro hvI
      have : blob v ∈ S := Finset.mem_image_of_mem blob hvI
      rw [blob_mkV] at this
      exact hr this
    obtain ⟨u, hu, hne, hdist⟩ := hmax v hv
    have hadj : c7Adj r (blob u) := by
      simpa [v, blob_mkV] using (blowupC7_dist_le_one_iff hm v u hne).mp hdist
    exact ⟨blob u, Finset.mem_image_of_mem blob hu, hadj⟩
  have hScard : S.card = 3 := c7_maxIndep_card S hS1 hS2
  have hcard : I.card = (S ×ˢ (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun u _ => (blob u, copyIdx u)) ?_ ?_ ?_
    · intro u hu
      simp [(hfull u).mp hu]
    · intro u₁ _ u₂ _ heq
      have h1 : blob u₁ = blob u₂ := congrArg Prod.fst heq
      have h2 : copyIdx u₁ = copyIdx u₂ := congrArg Prod.snd heq
      rw [← mkV_blob_copyIdx u₁, ← mkV_blob_copyIdx u₂, h1, h2]
    · intro p hp
      rcases p with ⟨r, c⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
      refine ⟨mkV r c, (hfull _).mpr (by simpa [blob_mkV] using hp), ?_⟩
      simp [blob_mkV, copyIdx_mkV]
  rw [hcard, Finset.card_product, hScard, Finset.card_univ, Fintype.card_fin]

private lemma blowupC7_d2_card {m : ℕ} (hm : 0 < m) (I : Finset (Fin (7 * m)))
    (hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ (u ≠ v ∧ (blowupC7 m).dist u v ≤ 2))
    (hmax : ∀ v ∉ I, ∃ u ∈ I, v ≠ u ∧ (blowupC7 m).dist v u ≤ 2) :
    I.card = 2 := by
  let S : Finset (Fin 7) := I.image blob
  have hinj : Set.InjOn blob (I : Set (Fin (7 * m))) := by
    intro u hu v hv hbu
    by_contra hne
    have hd : c7Dist (blob u) (blob v) ≤ 2 := by
      rw [hbu, c7Dist_self]
      decide
    exact hind u hu v hv hne ⟨hne, (blowupC7_dist_le_two_iff hm u v).mpr hd⟩
  have hS1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ c7Dist a b ≤ 2 := by
    intro a ha b hb hab hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hne : u ≠ v := fun h => hab (congrArg blob h)
    exact hind u hu v hv hne ⟨hne, (blowupC7_dist_le_two_iff hm u v).mpr hd⟩
  have hS2 : ∀ r : Fin 7, r ∉ S → ∃ a ∈ S, c7Dist r a ≤ 2 := by
    intro r hr
    let v : Fin (7 * m) := mkV r ⟨0, hm⟩
    have hv : v ∉ I := by
      intro hvI
      have : blob v ∈ S := Finset.mem_image_of_mem blob hvI
      rw [blob_mkV] at this
      exact hr this
    obtain ⟨u, hu, _, hdist⟩ := hmax v hv
    have hd : c7Dist r (blob u) ≤ 2 := by
      simpa [v, blob_mkV] using (blowupC7_dist_le_two_iff hm v u).mp hdist
    exact ⟨blob u, Finset.mem_image_of_mem blob hu, hd⟩
  have hScard : S.card = 2 := c7_sq_maxIndep_card S hS1 hS2
  rw [← hScard]
  exact (Finset.card_image_of_injOn hinj).symm

private lemma blowupC7_d3_card {m : ℕ} (hm : 0 < m) {d : ℕ} (hd : 3 ≤ d)
    (I : Finset (Fin (7 * m)))
    (hind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ (u ≠ v ∧ (blowupC7 m).dist u v ≤ d))
    (hmax : ∀ v ∉ I, ∃ u ∈ I, v ≠ u ∧ (blowupC7 m).dist v u ≤ d) :
    I.card = 1 := by
  have hne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨u, hu, _⟩ := hmax (mkV 0 ⟨0, hm⟩) (by simp [hemp])
    simp [hemp] at hu
  obtain ⟨u, hu⟩ := hne
  have hsub : I = {u} := by
    ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hvu
      have hdist : (blowupC7 m).dist v u ≤ d :=
        le_trans (blowupC7_dist_le_three hm v u) hd
      exact hind v hv u hu hvu ⟨hvu, hdist⟩
    · rintro rfl
      exact hu
  simp [hsub]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨count, order, representative, _, hrep⟩
  let m : ℕ := (Finset.univ.sup order) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hqual :
      (blowupC7 m).Connected ∧
      (blowupC7 m).diam = 3 ∧
      (∀ u v : Fin (7 * m), (blowupC7 m).Adj u v →
        ¬ (∀ w : Fin (7 * m), (w = u ∨ (blowupC7 m).Adj u w) ↔ (w = v ∨ (blowupC7 m).Adj v w))) ∧
      (∀ d : ℕ, 1 ≤ d →
        ∀ I J : Finset (Fin (7 * m)),
          ((∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ (u ≠ v ∧ (blowupC7 m).dist u v ≤ d)) ∧
           (∀ v ∉ I, ∃ u ∈ I, v ≠ u ∧ (blowupC7 m).dist v u ≤ d)) →
          ((∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ (u ≠ v ∧ (blowupC7 m).dist u v ≤ d)) ∧
           (∀ v ∉ J, ∃ u ∈ J, v ≠ u ∧ (blowupC7 m).dist v u ≤ d)) →
          I.card = J.card) := by
    refine ⟨blowupC7_connected hm, blowupC7_diam hm, blowupC7_noTrueTwins hm, ?_⟩
    intro d hd I J ⟨hI1, hI2⟩ ⟨hJ1, hJ2⟩
    by_cases hd1 : d = 1
    · subst hd1
      rw [blowupC7_d1_card hm I hI1 hI2, blowupC7_d1_card hm J hJ1 hJ2]
    · by_cases hd2 : d = 2
      · subst hd2
        rw [blowupC7_d2_card hm I hI1 hI2, blowupC7_d2_card hm J hJ1 hJ2]
      · have hd3 : 3 ≤ d := by omega
        rw [blowupC7_d3_card hm hd3 I hI1 hI2, blowupC7_d3_card hm hd3 J hJ1 hJ2]
  obtain ⟨i, e, _⟩ := hrep (7 * m) (blowupC7 m) hqual
  have hcard : 7 * m = order i := by
    have := Fintype.card_congr e
    simpa using this
  have hle : order i ≤ Finset.univ.sup order := Finset.le_sup (Finset.mem_univ i)
  omega
