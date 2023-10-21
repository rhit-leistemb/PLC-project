#lang racket

(provide eval-one-exp y2 advanced-letrec)
(require "../chez-init.rkt")
(provide eval-one-exp)
(require racket/trace)
(provide add-macro-interpreter)
(define add-macro-interpreter (lambda x (error "nyi")))
(provide quasiquote-enabled?)
(define quasiquote-enabled?
  (lambda () (error "nyi"))) ; make this return 'yes if you're trying quasiquote

;; This is the starting code for the Y Combinator final
;; 1 point question.  Dump the y2 and advanced-letrec
;; into your interpreter to get the tests working.
;;
;; Only attempt the question if you are feeling very daring.

(define my-*p
  (lambda (self)
    (lambda (num times)
      (if (zero? times)
          0
          (+ num (self num (sub1 times)))))))

; The Y Combinator: A function that takes a function
; and returns a recursive version of that function

(define yp
  (lambda (self)
    (lambda (f)
      (f (lambda params
           (apply ((self self) f) params)))
      )))

(define y
  (yp yp))

(define my-*
  (y my-*p))



(define-syntax (basic-letrec stx)
  (syntax-case stx ()
    [(basic-letrec prod-name prod-body letrec-body)
     #'(let ((prod-name (y (lambda (prod-name) prod-body))))
         letrec-body)]))

(basic-letrec my-*2 (lambda (num times)
                      (if (zero? times)
                          0
                          (+ num (my-*2 num (sub1 times)))))
              (my-*2 3 4))

(define my-odd?
  (lambda (my-odd? my-even?)
    (lambda (num)
      (if (zero? num)
          #f
          (my-even? (sub1 num))))))
                      
(define my-even?
  (lambda (my-odd? my-even?)
    (lambda (num)
      (if (zero? num)
          #t
          (my-odd? (sub1 num))))))

;; STEP 1 first hand code y2

(define y2
  (lambda (which f1 f2)
    (nyi)))
  
;(define good-odd?
;  (y2 my-odd? my-odd? my-even?))

;(define good-even?
;  (y2 my-even? my-odd? my-even?))


(define-syntax (advanced-letrec stx)
  (syntax-case stx ()
    [(advanced-letrec ((fun-name fun-body)...) letrec-body)
     #'(error "nyi")]))

; just an example for you to see advanced letrec in action

;(advanced-letrec
; ((odd-last? (lambda (num)
;               (if (zero? num)
;                   #f
;                   (even-last? (sub1 num)))))
;  (even-last? (lambda (num)
;                (if (zero? num)
;                    #t
;                    (odd-last? (sub1 num))))))
; (even-last? 6))

(define-syntax nyi
  (syntax-rules ()
    ([_]
     [error "nyi"])))

;-------------------+
;                   |
;   sec:DATATYPES   |
;                   |
;-------------------+

(define isLit?
  (lambda (x)
    (ormap
     (lambda (pred) (pred x))
     (list number? vector? boolean? symbol? string? null?))))

(define-datatype expression expression?
  [var-exp
   (id symbol?)]
  [quote-exp
   (datum scheme-value?)]
  [lit-exp        ; "Normal" data
   (datum isLit?)]
  [lambda-exp
   (args (lambda (x) (or (pair? x) (symbol? x) (null? x))))
   (body (list-of? expression?))]
  [app-exp
   (rator expression?)
   (rand (list-of? expression?))]
  [set!-exp
   (id symbol?)
   (var-exp expression?)]
  [if-exp
   (condit expression?)
   (then expression?)]
  [if-else-exp
   (condit expression?)
   (then expression?)
   (else expression?)]
  [cond-exp
   (conds (list-of? expression?))         ;split cond into its conditional-statements and bodies        
   (bodies (list-of? expression?))]
  [begin-exp
    (bodies (list-of? expression?))]
  [let-exp
   (vars (list-of? symbol?))
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [let*-exp
   (vars (list-of? symbol?))
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [letrec-exp
   (names (list-of? symbol?))
   (vars (list-of? (list-of? symbol?)))
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [named-let-exp
   (name symbol?)
   (vars (list-of? symbol?))
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [and-exp
   (conds (list-of? expression?))]
  [or-exp
   (conds (list-of? expression?))]
  [while-exp
   (condit (expression?))
   (bodies (list-of? expression?))])

(define scheme-value?
  (lambda (x) #t))

;environment type definitions
(define-datatype environment environment?
  [empty-env-record] ;null env
  [extended-env-record
   (var (lambda (x) (or (pair? x) (symbol? x) (null? x))))
   (varValues (list-of? scheme-value?))
   (parentEnv environment?)]
  [recur-extended-env-record
   (names (list-of? symbol?))
   (vars (list-of? (list-of? symbol?)))
   (varValues (list-of? scheme-value?))
   (parentEnv environment?)])

;primitive procedures definitions
(define *prim-proc-names* '(+ - * / = < <= > >= eq? equal? eqv?
                              add1 sub1 zero? null? not
                              cons car cdr caar cadr cdar cddr caaar caadr cadar cdaar caddr cdadr cddar cdddr
                              list assq length list-tail
                              list? pair? procedure? number? vector? symbol? atom? negative? positive?
                              list->vector vector->list vector make-vector vector-ref vector-set!
                              display newline void append exit quotient append
                              map apply))


; datatype for procedures.  At first there is only one
; kind of procedure, but more kinds will be added later.

(define-datatype proc-val proc-val?
  [prim-proc
   (name symbol?)]
  [closure
   (ids (lambda (x) (or symbol? (list-of? symbol?))))
   (bodies (list-of? scheme-value?))
   (env environment?)])


  
;-------------------+
;                   |
;    sec:PARSER     |
;                   |
;-------------------+

; This is a parser for simple Scheme expressions, such as those in EOPL 3.1 thru 3.3.

; Helper procedures to make the parser a little bit saner.
(define 1st car)
(define 2nd cadr)
(define 3rd caddr)
(define 4th cadddr)

(define parse-exp     
  (lambda (datum)
    (cond
      [(symbol? datum) (var-exp datum)]
      [(isLit? datum) (lit-exp datum)]
      [(pair? datum)
       (cond
         [(equal? (1st datum) 'quote)
          (make-quote datum)]
         [(equal? (1st datum) 'set!)
          (make-set! datum)]
         [(equal? (1st datum) 'if)
          (make-if datum)]
         [(eqv? (1st datum) 'lambda) ;handles both types of lambda
          (make-lambda datum)]
         [(eqv? (1st datum) 'quote)
          (lit-exp datum)]
         [(eqv? (1st datum) 'let)
          (make-let datum)]
         [(eqv? (1st datum) 'let*)
          (make-let* datum)]
         [(eqv? (1st datum) 'letrec)
          (make-letrec datum)]
         [(eqv? (1st datum) 'cond)
          (make-cond (cdr datum))]
         [(eqv? (1st datum) 'begin)
          (begin-exp (map parse-exp (cdr datum)))]
         [(eqv? (1st datum) 'or)
          (or-exp (map parse-exp (cdr datum)))]
         [(eqv? (1st datum) 'and)
          (and-exp (map parse-exp (cdr datum)))]
         [(eqv? (1st datum) 'while)
          (while-exp (parse-exp (2nd datum)) (map parse-exp (cddr datum)))]
         [else (cond
                 [(not (list? datum)) (error 'parse-exp "parse-error" )]
                 [else (app-exp (parse-exp (1st datum))
                                (map parse-exp (cdr datum)))])])]
      [else (error 'parse-exp "bad expression: ~s" datum)])))

(define make-quote
  (lambda (datum)
    (if (or (not (null? (cdr datum))) (null? (cddr datum)))
        (quote-exp (2nd datum))
        (error 'parse-exp "invalid arguments to quote-exp: ~s" datum))))

(define make-set!
  (lambda (datum)
    (cond [(not (equal? (length datum) 3))  (error 'parse-exp "parse-error" )]
          [else (set!-exp (2nd datum) (parse-exp (3rd datum)))])))

(define make-lambda
  (lambda (datum)
    (cond
      [(< (length datum) 3)  (error 'parse-exp "parse-error" )]
      ;[ (not (andmap symbol? (2nd datum))) (error 'parse-exp "parse-error" )]
      [else (lambda-exp (2nd datum) (map parse-exp (cddr datum)))])))

(define make-if
  (lambda (datum)
    (cond
      [(or (< (length datum) 3) (> (length datum) 4)) (error 'parse-exp "parse-error" )]
      [(null? (2nd datum)) (error 'parse-exp "parse-error" )]
      [else (if (equal? (length datum) 3)
                (if-exp (parse-exp (2nd datum)) (parse-exp(3rd datum)))
                (if-else-exp (parse-exp (2nd datum)) (parse-exp (3rd datum)) (parse-exp (4th datum))))])))

(define make-let
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (make-named-let datum)]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (1st x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let-exp
             (map 1st (2nd datum)) ;vars
             (map parse-exp (map cadr (2nd datum))) ;varvalues
             (map parse-exp (cddr datum)))]))) ;innerbody

(define make-let*
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (make-named-let datum)]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (1st x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let*-exp
             (map 1st (2nd datum))
             (map parse-exp (map cadr (2nd datum)))
             (map parse-exp (cddr datum)))])))

(define make-letrec
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (1st x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (letrec-exp
             (map 1st (2nd datum)) ;vars
             (map (lambda (x) (2nd (2nd x))) (2nd datum)) ;innerLambda param
             (map (lambda (x) (parse-exp (3rd (2nd x)))) (2nd datum)) ;innerLambda body
             (map parse-exp (cddr datum)))]))) ;inner body

(define make-named-let
  (lambda (datum)
    (cond
      [(not (list? (3rd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (3rd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 3) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (1st x))) (3rd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cdddr datum))  (error 'parse-exp "parse-error" )]
      [else (named-let-exp
             (2nd datum)
             (map 1st (3rd datum))
             (map parse-exp (map 2nd (3rd datum)))
             (map parse-exp (cdddr datum)))])))

(define make-cond
  (lambda (datum)
    (let ([conds (map (lambda (x) (if (eq? (1st x) 'else)
                                      (lit-exp #t)
                                      (parse-exp (1st x)))) datum)]
          [bodies (map (lambda (x) (parse-exp (2nd x))) datum)])
      (cond-exp conds bodies))))

;-------------------+
;                   |
; sec:ENVIRONMENTS  |
;                   |
;-------------------+
; Environment definitions for CSSE 304 Scheme interpreter.  
; Based on EoPL sections 2.2 and 2.3

(define empty-env
  (lambda ()
    (empty-env-record)))

(define extend-env
  (lambda (vars varValues parentEnv)
    (extended-env-record vars (map box varValues) parentEnv)))

(define extend-env-recur
  (lambda (names vars varValues parentEnv)
    (recur-extended-env-record names vars (map box varValues) parentEnv)))

;we also differentiate between a single-var and multi-var lambda here
;if single-var -> one var represent all of the env values
;if multi-var -> there are multiple vars that correspond to multiple env values
;differentiate by passing back a list with 'single and 'multi
(define list-find-position
  (lambda (sym los)
    (let loop ([los los] [pos 0])
      (cond 
        [(null? los) #f]
        [(eq? sym (car los)) pos]
        [else (loop (cdr los) (add1 pos))]))))

;new apply-env 
(define apply-env
  (lambda (env var)
    ;cases for when it receive a closure? cannot directly unbox
    ;where does the inside of a closure get directly evaluated? why are we bothering with closures???
    (let (
          (returnVal (apply-env-ref env var)))
      (if (box? returnVal)
          (deref returnVal)
          returnVal))))


(define deref
  (lambda (ref)
    (unbox ref)))

(define set-ref!
  (lambda (ref newVal)
    (set-box! ref newVal)))


;old apply-env now called this
;made recursive calls inside match, anywhere else we need to modify?
(define apply-env-ref
  (lambda (env var) 
    (cases environment env 
      [empty-env-record () (apply-global-env var)]
      ;(error 'env "variable ~s not found." var)]
      [extended-env-record (vars varValues parentEnv)
                           (let ([posResult (list-find-position var vars)])
                             (if (number? posResult)
                                 (list-ref varValues posResult)
                                 (apply-env-ref parentEnv var)))]
      [recur-extended-env-record (names vars varValues parentEnv)
                                 (let ([posResult (list-find-position var names)])
                                   (if (number? posResult)
                                       (closure (list-ref vars posResult) (list (list-ref varValues posResult)) env)
                                       (apply-env-ref parentEnv var)))])))

(define apply-global-env
  (lambda (var)
    (cases environment global-env
      [empty-env-record ()
                        (error 'global-env
                               "This should never happen")]
      [extended-env-record (vars varvalues env)
                           (let ([pos (list-find-position var vars)])
                             (if (number? pos)
                                 (list-ref varvalues pos)
                                 (error 'global-env
                                        "Symbol ~s is not bound in global env"
                                        var)))]
      [recur-extended-env-record (names vars varvalues parentEnv)
                                 ;down below is carbon copy of what i put in extended-env-record
                                 (let ([pos (list-find-position var vars)])
                                   (if (number? pos)
                                       (list-ref varvalues pos)
                                       (error 'global-env
                                              "Symbol ~s is not bound in global env"
                                              var)))]
      )))

;for now, our initial global environment only contains
;procedure names.  Recall that an environment associates
;a value (not an expression) with an identifier.

(define init-env         
  (extend-env *prim-proc-names*
              (map prim-proc *prim-proc-names*)
              (empty-env)))

;-----------------------+
;                       |
;  sec:SYNTAX EXPANSION |
;                       |
;-----------------------+
(define syntax-expand
  (lambda (exp)
    (cases expression exp
      [if-else-exp (condit then else) (if-else-exp (syntax-expand condit) (syntax-expand then) (syntax-expand else))]
      [if-exp (condit then) (if-exp (syntax-expand condit) (syntax-expand then))]
      [lambda-exp (id body) (lambda-exp id (map syntax-expand body))]
      [app-exp (rator rand) (app-exp (syntax-expand rator) (map syntax-expand rand))]
      [let-exp (vars varvalues body) (expand-let vars varvalues body)]
      [let*-exp (vars varvalues bodies) (expand-let* vars varvalues bodies)]
      [letrec-exp (names vars varvalues bodies) (expand-letrec names vars varvalues bodies)]
      [named-let-exp (name vars varvalues body) (syntax-expand (letrec-exp (list name) (list vars) body (list (app-exp (var-exp name) varvalues))))]
      [or-exp (args) (expand-or args)]
      [and-exp (args) (expand-and args)]
      [begin-exp (bodies) (expand-begin bodies)]
      [cond-exp (conds bodies)(expand-cond conds bodies)]
      [while-exp (condit bodies) (while-exp (syntax-expand condit) (map syntax-expand bodies))]
      [else exp])))

;implement cond as a series of if statements
(define expand-cond
  (lambda (conds bodies)
    (if (empty? (cdr conds))
        (if-exp (syntax-expand (1st conds))
                (syntax-expand (1st bodies)))
        (if-else-exp (syntax-expand (1st conds))
                     (syntax-expand (1st bodies))
                     (expand-cond (cdr conds) (cdr bodies))))))

;implement begin as a let
(define expand-begin
  (lambda (bodies)
    (syntax-expand (let-exp '() '() (map syntax-expand bodies)))))

(define expand-or
  (lambda (args)
    (cond
      [(null? args) (lit-exp #f)]
      [(equal? 1 (length args)) (syntax-expand (1st args))]
      [else (if-else-exp (syntax-expand (1st args))
                         (syntax-expand (1st args))
                         (expand-or (cdr args)))])))

;implement let as a series of lambdas
(define expand-let
  (lambda (syms values body)
    (app-exp (lambda-exp syms (map syntax-expand body)) (map syntax-expand values))))
  

(define expand-let*
  (lambda (vars varvalues bodies)
    (1st (let loop ([vars vars] [varvalues varvalues])
           (cond [(null? vars) (map syntax-expand bodies)]
                 [(list (app-exp (lambda-exp (list (1st vars)) (loop (cdr vars) (cdr varvalues)))  (list (syntax-expand (1st varvalues)))))])))))

(define expand-letrec
  (lambda (names vars varvalues bodies)
    (letrec-exp names vars (map syntax-expand varvalues) (map syntax-expand bodies))))

(define expand-and
  (lambda (args)
    (if (empty? args)
        (lit-exp #t)
        (if (empty? (cdr args))
            (if-else-exp (syntax-expand (1st args))
                         (syntax-expand (1st args))
                         (lit-exp #f))
            (if-else-exp (syntax-expand (1st args))
                         (expand-and (cdr args))
                         (lit-exp #f))))))


;---------------------------------------+
;                                       |
; sec:CONTINUATION DATATYPE and APPLY-K |
;                                       |
;---------------------------------------+

; To be added in assignment 18a.

;-------------------+
;                   |
;  sec:INTERPRETER  |
;                   |
;-------------------+

;------------+
;  sub-sec:  |
; EVALUATION |
;------------+
(define global-env init-env)

; top-level-eval evaluates a form in the global environment
(define top-level-eval
  (lambda (form)
    ; later we may add things that are not expressions.
    (eval-exp form (empty-env))))

; eval-exp is the main component of the interpreter
(define eval-exp
  (lambda (exp env)
    (cases expression exp
      [lit-exp (datum) datum]
      [quote-exp (datum) datum]
      [if-exp (condit then) (when (eval-exp condit env) (eval-exp then env))]
      [if-else-exp (condit then else) (if (eval-exp condit env)
                                          (eval-exp then env)
                                          (eval-exp else env))]
      [lambda-exp (args body) (closure args body env)]
      [let-exp (vars varvalues body) (eval-bodies body (extend-env vars (eval-rands varvalues env) env))]
      [let*-exp (vars varvalues body) (eval-bodies body (extend-env vars (eval-rands varvalues env) env))]
      [letrec-exp (names vars varvalues body) (let ([nEnv (extend-env-recur names vars varvalues env)])
                                                (let loop ([body body])
                                                  (if (null? (cdr body))
                                                      (eval-exp (1st body) nEnv)
                                                      (begin (eval-exp (1st body) nEnv)
                                                             (loop (cdr body))))))]
      [while-exp (condit bodies) (let while () (cond [(eval-exp condit env) (let loop ([bodies bodies]) (cond [(null? bodies) (while)]
                                                                                                              [else (begin (eval-exp (1st bodies) env)
                                                                                                                           (loop (cdr bodies)))]))]))]
      [var-exp (id) (apply-env env id)] ;problem here??
      [app-exp (rator rands) (let (
                                   [proc-value (eval-exp rator env)] ;pulls values from env
                                   [args (eval-rands rands env)])    ;evaluates passed args
                               (apply-proc proc-value args))]
      ;using boxes
      [set!-exp (id exp)
                (set-ref!
                 (apply-env-ref env id)
                 (eval-exp exp env))]
      [else (error 'eval-exp "Bad abstract syntax: ~a" exp)])))

; evaluate the list of operands, putting results into a list

(define eval-rands
  (lambda (rands env)
    (map (lambda (e) (eval-exp e env)) rands)))

(define eval-bodies
  (lambda (bodies env)
    (if (equal? 1 (length bodies))
        (eval-exp (1st bodies) env)
        (begin
          (eval-exp (1st bodies) env)
          (eval-bodies (cdr bodies) env)))))

;------------+
;  sub-sec:  |
;   APPLY    |
;------------+

;  Apply a procedure to its arguments.
;  At this point, we only have primitive procedures.  
;  User-defined procedures will be added later.

(define apply-proc
  (lambda (proc-value args)
    (cases proc-val proc-value
      [prim-proc (op) (apply-prim-proc op args)]
      [closure (ids bodies env) (let ([ids-and-args (get-ids-and-args ids args)])
                                  (let ([nEnv (extend-env (cond
                                                            [(null? ids-and-args) '()]
                                                            [else (1st ids-and-args)])
                                                          (cond
                                                            [(null? ids-and-args) '()]
                                                            [else (cdr ids-and-args)])
                                                          env)])
                                    (let loop ([bodies bodies])
                                      (cond
                                        [(null? (cdr bodies)) (eval-exp (if (box? (1st bodies))
                                                                            (deref (1st bodies))
                                                                            (1st bodies))
                                                                        nEnv)]
                                        [else (begin
                                                (eval-exp (if (box? (1st bodies))
                                                              (deref (1st bodies))
                                                              (1st bodies)) nEnv)
                                                (loop (cdr bodies)))]))))]
      [else (error 'apply-proc
                   "Attempt to apply bad procedure: ~s" 
                   proc-value)])))

(define get-ids-and-args
  (lambda (ids args)
    (cond
      [(null? ids) '()]
      [(list? ids) (cons ids args)]
      [(symbol? ids) (cons (list ids) (list args))]
      [else
       (cons (get-ids ids) (get-args ids args))
       ]
      )
    )
  )

(define get-ids
  (lambda (ids)
    (cond
      [(null? ids) '()]
      [(null? (cdr ids)) ids]
      [(pair? (cdr ids)) (cons (1st ids) (get-ids (cdr ids)))]
      [else (cons (1st ids) (list (cdr ids)))]
      )
    )
  )

(define get-args
  (lambda (ids args)
    (cond
      [(null? args) '()]
      [(null? (cdr ids)) args]
      [(pair? (cdr ids)) (cons (1st args) (get-args (cdr ids) (cdr args)))]
      [else (cons (1st args) (list (cdr args)))]
      )
    )
  )

; Usually an interpreter must define each 
; built-in procedure individually.  We are "cheating" a little bit.

(define apply-prim-proc
  (lambda (prim-proc args)
    (case prim-proc
      ;Two args
      [(+) (apply + args)]
      [(-) (apply - args)]
      [(*) (apply * args)]
      [(/) (apply / args)]
      [(=) (= (1st args) (2nd args))]
      [(<) (apply < args)]
      [(<=) (apply <= args)]
      [(>) (apply > args)]
      [(>=) (apply >= args)]
      [(eq?) (apply eq? args)]
      [(equal?) (apply equal? args)]
      [(eqv?) (apply eqv? args)]
      [(assq) (apply assq args)] ;searches through the car of each element of a list, and returns the element that matches
      [(quotient) (apply quotient args)]
      [(list-tail) (apply list-tail args)]
      [(vector-ref) (apply vector-ref args)]
      ;One arg
      [(add1) (+ (1st args) 1)]
      [(sub1) (- (1st args) 1)]
      [(zero?) (equal? (1st args) 0)]
      [(null?) (null? (1st args))]
      [(not) (not (1st args))]
      [(make-vector) (make-vector (1st args))]
      [(display) (display args)]
      ;Type checks
      [(list?) (list? (1st args))]
      [(pair?) (pair? (1st args))]
      [(procedure?) (cond
                      [(and (list? args)(list? (1st args))) (proc-val? (1st args))]
                      [(and (list? args)(not (list? (1st args))))(proc-val? args)]
                      [else #f])]
      [(number?) (number? (1st args))]
      [(vector?) (vector? (1st args))]
      [(symbol?) (symbol? (1st args))]
      [(atom?) (if (or (number? (1st args)) (symbol? (1st args)) (string? (1st args)))
                   #t
                   #f)]   ;Determines whether or not a value is a number, a symbol, or a string.
      [(list->vector) (list->vector (1st args))]
      [(vector->list) (vector->list (1st args))]
      ;List functions      
      [(cons) (cons (1st args) (2nd args))]
      [(car) (1st (1st args))]
      [(cdr) (cdr (1st args))]
      [(caar) (caar (1st args))]
      [(cadr) (2nd (1st args))]
      [(cdar) (cdar (1st args))]
      [(cddr) (cddr (1st args))]
      [(caaar) (caaar (1st args))]
      [(caadr) (caadr (1st args))]
      [(cadar) (cadar (1st args))]
      [(cdaar) (cdaar (1st args))]
      [(caddr) (3rd (1st args))]
      [(cdadr) (cdadr (1st args))]
      [(cddar) (cddar (1st args))]
      [(cdddr) (cdddr (1st args))]
      [(length) (length (1st args))]
      [(map) (make-map (1st args) (2nd args))]
      [(apply) (apply-proc (1st args) (2nd args))]
      [(list) (apply list args)]
      [(append) (apply append args)]
      ;Variable arg count
      [(vector) (apply vector args)]
      [(vector-set!) (vector-set! (1st args) (2nd args) (3rd args))]
      ;No args
      [(newline) (newline)]
      [else (error 'apply-prim-proc "Bad primitive procedure name: ~s" prim-proc)])))

(define make-map
  (lambda (proc args)
    (cases proc-val proc
      [prim-proc (name) (let loop ([args args])
                          (if (null? args)
                              '()
                              (cons (apply-prim-proc name (list (1st args))) (loop (cdr args)))))]
      [closure (params body env) (let loop ([args args])
                                   (if (null? args)
                                       '()
                                       (cons (apply-proc proc (list (1st args))) (loop (cdr args)))))]
      [else (error 'my-map "Invalid proc-val: ~s" proc)])))

(define rep      ; "read-eval-print" loop.
  (lambda ()
    (display "--> ")
    ;; notice that we don't save changes to the environment...
    (let ([answer (top-level-eval (syntax-expand (parse-exp (read))))])
      ;; TODO: are there answers that should display differently?
      (pretty-print answer) (newline)
      (rep))))  ; tail-recursive, so stack doesn't grow.

(define eval-one-exp
  (lambda (x)
    (top-level-eval (syntax-expand (parse-exp x)))))