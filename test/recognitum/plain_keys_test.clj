(ns recognitum.plain-keys-test
  "A type whose name is marked `^:plain-keys` keeps its fields under keywords with no namespace.
  The ids of its checks stay keywords in the namespace that defines it."
  (:require
   [clojure.edn :as edn]
   [clojure.test :refer [deftest is testing]]
   [recognitum.core :as rec]))

(rec/defchecks priced [price]
  rec/checks
  (price-positive [] (pos? price)))

(defprotocol Described (described [x]))

(rec/defproven ^:plain-keys Bun [kind grams ^:optional price ^:optional seeds]
  ^{:when-extant price}
  priced
  (price [] price)

  rec/checks
  (kind  [] (string? kind))
  (grams [] (pos-int? grams))
  (seeds [] (set? seeds))
  (light [grams] "a bun weighs at most 100 g" (<= grams 100))
  (named-seeds [] (rec/when-extant seeds (every? string? seeds)))

  Described
  (described [_] (str kind ", " grams " g, " (pr-str price))))

(rec/defproven-in ^:plain-keys Dough [grams ^:optional proofed]
  rec/checks
  (grams   [] (pos-int? grams))
  (proofed [] (boolean? proofed)))

(rec/defproven ^{:plain-keys false} Loaf [grams]
  rec/checks
  (grams [] (pos-int? grams)))

(rec/defproven ^:plain-keys Bagel [grams]
  rec/checks
  (grams [] (pos-int? grams)))

(rec/defproven ^:plain-keys Pretzel [grams]
  rec/checks
  (grams [] (pos-int? grams)))

(rec/defproven ^:plain-keys Sample [price]
  priced
  (price [] price)

  rec/checks
  (^:override recognitum.plain-keys-test/price-positive [] (<= 0 price)))

(def ^:private bun (map->Bun {:kind "rye" :grams 80}))

(defn- thrown
  "The ex-data of what calling `f` throws, or nil where `f` returns."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- failed-and-blocked
  "The ids of the checks that failed and of those that were blocked in what calling `f` throws."
  [f]
  (let [{:keys [failed blocked]} (thrown f)]
    {:failed (set (keys failed)) :blocked (set blocked)}))

(defn- refusal
  "The `:message` of the refusal of `form`, evaluated in this namespace, or nil when it is accepted."
  [form]
  (try (binding [*ns* (the-ns 'recognitum.plain-keys-test)] (eval form)) nil
       (catch clojure.lang.Compiler$CompilerException e (:message (ex-data (ex-cause e))))))

(deftest values-read-as-maps-with-plain-keys
  (is (rec/sealed? bun))
  (is (= {:kind "rye" :grams 80} bun))
  (is (= ["rye" 80] (let [{:keys [kind grams]} bun] [kind grams])))
  (is (= bun (dissoc (->Bun "rye" 80 5 #{}) :price :seeds)))
  (is (= "rye, 80 g, nil" (described bun)))
  (testing "a key in the type's namespace is not a key of the type"
    (is (nil? (::kind bun)))
    (is (= {:error :recognitum/undeclared-keys :keys #{::grams}}
           (select-keys (thrown #(map->Bun {:kind "rye" ::grams 80})) [:error :keys])
           (select-keys (thrown #(assoc bun ::grams 80)) [:error :keys]))))
  (testing "a false flag leaves the keys in the namespace"
    (is (= {::grams 1} (map->Loaf {::grams 1})))))

(deftest values-of-two-types-are-equal-where-their-entries-are
  (is (= (->Bagel 80) (->Pretzel 80)))
  (is (= (hash (->Bagel 80)) (hash (->Pretzel 80))))
  (is (not= (->Bagel 80) (->Pretzel 81))))

(deftest check-ids-stay-in-the-namespace
  (is (= #{::kind ::grams ::seeds ::light ::named-seeds ::price-positive} (rec/checks-of rec/every Bun)))
  (is (= #{::kind ::grams ::seeds} (rec/checks-of rec/shape Bun)))
  (is (= #{::grams ::light} (rec/checks-of (rec/reading :grams) Bun)))
  (is (= #{} (rec/checks-of (rec/reading ::grams) Bun))))

(deftest a-check-waits-on-the-shape-check-of-a-field-it-reads
  (testing "a wait that is written"
    (is (= {:failed #{::grams} :blocked #{::light}}
           (failed-and-blocked #(assoc bun :grams "80")))))
  (testing "a wait that follows from the read"
    (is (= {:failed #{::seeds} :blocked #{::named-seeds}}
           (failed-and-blocked #(assoc bun :seeds 1))))))

(deftest writes-run-the-checks-that-read-the-key
  (is (rec/sealed? (assoc bun :grams 90)))
  (is (= {:failed #{::light} :blocked #{}} (failed-and-blocked #(assoc bun :grams 101))))
  (is (= #{:grams} (:missing (thrown #(dissoc bun :grams)))))
  (testing "a bundle bound under :when-extant"
    (is (rec/sealed? (assoc bun :price 3)))
    (is (= {:failed #{::price-positive} :blocked #{}} (failed-and-blocked #(assoc bun :price -3))))))

(deftest an-override-keeps-the-id-of-the-bundle-check
  (is (= #{::price-positive} (rec/checks-of (rec/reading :price) Sample)))
  (is (rec/sealed? (->Sample 0)))
  (is (= {:failed #{::price-positive} :blocked #{}} (failed-and-blocked #(->Sample -1)))))

(deftest absent-fields-are-named-by-their-keys
  (is (= #{:grams :kind} (:missing (thrown #(map->Bun {})))))
  (is (= {:absent :grams} (get-in (rec/probe Bun {:kind "rye"} rec/every) [:failed ::grams :data]))))

(deftest drafts-seal-and-remember
  (let [d (assoc (rec/draft bun) :grams 500)]
    (is (= {:failed #{::light} :blocked #{}} (failed-and-blocked #(rec/seal d))))
    (is (= bun (rec/seal (assoc d :grams 80))))
    (is (= [bun] (rec/seal-all [(assoc d :grams 80)]))))
  (testing "a value of a defproven-in type"
    (let [d (map->Dough {:grams 500})]
      (is (true? (rec/check d rec/every)))
      (is (true? (rec/proves? d ::grams)))
      (is (false? (rec/proves? (assoc d :grams 600) ::grams)))
      (testing "keeps what it passed over a write of another field"
        (let [d (assoc d :proofed true)]
          (is (true? (rec/check d ::proofed)))
          (is (true? (rec/proves? d ::grams))))))))

(deftest printed-values-read-back
  (is (= "#recognitum.plain-keys-test/Bun {:kind \"rye\", :grams 80}" (pr-str bun)))
  (let [back (edn/read-string {:readers {'recognitum.plain-keys-test/Bun map->Bun}} (pr-str bun))]
    (is (rec/sealed? back))
    (is (= bun back))))

;; The types of the next two tests have no shape check, whose id would clash whatever the field's key.
(deftest a-concern-named-after-a-field-is-refused
  (is (nil? (refusal '(rec/defproven ^:plain-keys Tin [width] rec/checks))))
  (is (re-find #"width is the name of a field of" (str (refusal '(rec/defconcern width "How wide."))))))

(deftest a-field-named-after-a-concern-is-refused
  (is (nil? (refusal '(rec/defconcern origin "Where it is from."))))
  (is (re-find #"the field origin of Tray has the id of a concern"
               (str (refusal '(rec/defproven ^:plain-keys Tray [origin] rec/checks))))))

(deftest a-redefinition-may-change-the-keys
  (is (nil? (refusal '(rec/defproven Rack [slots] rec/checks (slots [] (pos-int? slots))))))
  (let [make #(binding [*ns* (the-ns 'recognitum.plain-keys-test)] (eval (list 'map->Rack %)))
        old (make {::slots 2})]
    (is (nil? (refusal '(rec/defproven ^:plain-keys Rack [slots] rec/checks (slots [] (pos-int? slots))))))
    (is (not (rec/sealed? old)))
    (is (= {::slots 2} old))
    (is (rec/sealed? (make {:slots 2})))
    (is (= :recognitum/undeclared-keys (:error (thrown #(rec/seal (rec/draft old))))))))
