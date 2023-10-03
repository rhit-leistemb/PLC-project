#lang racket

(require "../chez-init.rkt")
(provide eval-one-exp)

;-------------------+
;                   |
;   sec:DATATYPES   |
;                   |
;-------------------+

; parsed expression.  You'll probably want to replace this 
; code with your expression datatype from A11b

(define-datatype expression expression?
  [var-exp
   (id symbol?)]
  [quote-exp
   (id symbol?)]
  [bool-exp
   (data boolean?)]
  [string-exp
   (data string?)]
  [vec-exp
   (data vector?)]
  [lit-exp
   (data (lambda (x) (or (symbol? x) (number? x) (list? x))))]
  [lambda-exp
   (args (list-of? symbol?))
   (body (list-of? expression?))]
  [var-args-lambda-exp
   (args (list-of? symbol?))
   (body (list-of? expression?))]
  [app-exp
   (rator expression?)
   (rand (list-of? expression?))]
  [set!-exp
   (id symbol?)
   (var-exp expression?)]
  [if-else-exp
   (condit expression?)
   (then expression?)
   (else expression?)]
  [if-exp
   (condit expression?)
   (then expression?)]
  [let-exp
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [let*-exp
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [letrec-exp
   (varvalues (list-of? expression?))
   (body (list-of? expression?))]
  [named-let-exp
   (name symbol?)
   (syms (list-of? symbol?))
   (values (list-of? expression?))
   (body (list-of? expression?))])
	

;; environment type definitions

(define scheme-value?
  (lambda (x) #t))
  
(define-datatype environment environment?
  [empty-env-record]
  [extended-env-record
   (syms (list-of? symbol?))
   (vals (list-of? scheme-value?))
   (env environment?)])


; datatype for procedures.  At first there is only one
; kind of procedure, but more kinds will be added later.

(define-datatype proc-val proc-val?
  [prim-proc
   (name symbol?)])

  
;-------------------+
;                   |
;    sec:PARSER     |
;                   |
;-------------------+

; This is a parser for simple Scheme expressions, such as those in EOPL 3.1 thru 3.3.

; You will want to replace this with your parser that includes more expression types, more options for these types, and error-checking.

; Helper procedures to make the parser a little bit saner.
(define 1st car)
(define 2nd cadr)
(define 3rd caddr)
(define 4th cadddr)

; Again, you'll probably want to use your code from A11b

(define parse-exp     
  (lambda (datum)
    (cond
      [(null? datum) (error 'parse-exp "null exp: ~s" datum)]
      [(symbol? datum) (var-exp datum)]
      [(number? datum) (lit-exp datum)]
      [(boolean? datum) (bool-exp datum)]
      [(string? datum) (string-exp datum)]
      [(vector? datum) (vec-exp datum)]
      [(equal? (car datum) 'quote) (cond
                                     [(list? (cadr datum)) (lit-exp (cadr datum))]
                                     [(symbol? (cadr datum)) (lit-exp (cadr datum))]
                                     [else (parse-exp (cadr datum))])]
      [(equal? (car datum) 'set!)
       (cond
         [(not (equal? (length datum) 3))  (error 'parse-exp "parse-error" )]
         [else (set!-exp (cadr datum)
                         (parse-exp (caddr datum)))])]
      [(equal? (car datum) 'if)
       (make-if datum)]
      [(pair? datum)
       (cond
         [(eqv? (car datum) 'lambda)
          (make-lambda datum)]
         [(eqv? (car datum) 'quote)
          (lit-exp datum)]
         [(eqv? (car datum) 'let)
          (make-let datum)]
         [(eqv? (car datum) 'let*)
          (make-let* datum)]
         [(eqv? (car datum) 'letrec)
          (make-letrec datum)]
         [else (cond
                 [(not (list? datum)) (error 'parse-exp "parse-error" )]
                 [else (app-exp (parse-exp (1st datum))
                                (map parse-exp (cdr datum)))])])]
      [else (error 'parse-exp "bad expression: ~s" datum)])))

(define make-lambda
  (lambda (datum)
    (cond
      [(< (length datum) 3)  (error 'parse-exp "parse-error" )]
      [(not (list? (2nd datum))) (var-args-lambda-exp (parse-exp (2nd datum))
                                                      (map parse-exp (cddr datum)))]
      [ (not (andmap symbol? (2nd datum))) (error 'parse-exp "parse-error" )]
      [else (lambda-exp
             (2nd datum)
             (map parse-exp (cddr datum)))])))

(define make-if
  (lambda (datum)
    (cond
      [(or (< (length datum) 3) (> (length datum) 4)) (error 'parse-exp "parse-error" )]
      
      [(null? (2nd datum)) (error 'parse-exp "parse-error" )]
      [else (if (equal? (length datum) 3)
                (if-exp (parse-exp (2nd datum)) (parse-exp(3rd datum)))
                (if-else-exp (parse-exp (2nd datum)) (parse-exp (3rd datum)) (parse-exp (4th datum))))]
      )))

(define make-let
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (make-named-let datum)]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let-exp
             (map parse-exp (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-let*
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (let*-exp
             (map parse-exp (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-letrec
  (lambda (datum)
    (cond
      [(not (list? (2nd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (2nd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 2) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (2nd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cddr datum))  (error 'parse-exp "parse-error" )]
      [else (letrec-exp
             (map parse-exp (2nd datum))
             (map parse-exp (cddr datum)))])))

(define make-named-let
  (lambda (datum)
    (cond
      [(not (list? (3rd datum))) (error 'parse-exp "parse-error" )]
      [(not(andmap (lambda (x) (and (pair? x) (list? x) (= (length x) 2))) (3rd datum)))  (error 'parse-exp "parse-error" )]
      [(<= (length datum) 3) (error 'parse-exp "parse-error" )]
      [(not (andmap (lambda (x) (symbol? (car x))) (3rd datum))) (error 'parse-exp "parse-error" )]
      [(ormap null? (cdddr datum))  (error 'parse-exp "parse-error" )]
      [else (named-let-exp
             (2nd datum)
             (map car (2nd datum))
             (map (lambda (x) (parse-exp (cadr x))) (2nd datum))
             (map parse-exp (cdddr datum)))])))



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
  (lambda (syms vals env)
    (extended-env-record syms vals env)))

(define list-find-position
  (lambda (sym los)
    (let loop ([los los] [pos 0])
      (cond [(null? los) #f]
            [(eq? sym (car los)) pos]
            [else (loop (cdr los) (add1 pos))]))))
	    
(define apply-env
  (lambda (env sym) 
    (cases environment env 
      [empty-env-record ()      
                        (error 'env "variable ~s not found." sym)]
      [extended-env-record (syms vals env)
                           (let ((pos (list-find-position sym syms)))
                             (if (number? pos)
                                 (list-ref vals pos)
                                 (apply-env env sym)))])))


;-----------------------+
;                       |
;  sec:SYNTAX EXPANSION |
;                       |
;-----------------------+

; To be added in assignment 14.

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

; top-level-eval evaluates a form in the global environment

(define top-level-eval
  (lambda (form)
    ; later we may add things that are not expressions.
    (eval-exp form)))

; eval-exp is the main component of the interpreter

(define eval-exp
  (lambda (exp)
    (cases expression exp
      [lit-exp (datum) datum]
      [var-exp (id)
               (apply-env init-env id)]
      [app-exp (rator rands)
               (let ([proc-value (eval-exp rator)]
                     [args (eval-rands rands)])
                 (apply-proc proc-value args))]
      [else (error 'eval-exp "Bad abstract syntax: ~a" exp)])))

; evaluate the list of operands, putting results into a list

(define eval-rands
  (lambda (rands)
    (map eval-exp rands)))

;  Apply a procedure to its arguments.
;  At this point, we only have primitive procedures.  
;  User-defined procedures will be added later.

(define apply-proc
  (lambda (proc-value args)
    (cases proc-val proc-value
      [prim-proc (op) (apply-prim-proc op args)]
      ; You will add other cases
      [else (error 'apply-proc
                   "Attempt to apply bad procedure: ~s" 
                   proc-value)])))

;might have to add cr for variable number of cars and cdrs
(define *prim-proc-names* '(+ - * / = < <= > >= eq? equal?
                              add1 sub1 zero? null? not
                              cons car cdr caar cadr cdar cddr caaar caadr cadar cdaar caddr cdadr cddar cdddr
                              list assq length
                              list? pair? procedure? number? vector? symbol? atom?
                              list->vector vector->list vector make-vector vector-ref vector-set!
                              display newline))

(define init-env         ; for now, our initial global environment only contains 
  (extend-env            ; procedure names.  Recall that an environment associates
   *prim-proc-names*   ;  a value (not an expression) with an identifier.
   (map prim-proc      
        *prim-proc-names*)
   (empty-env)))

; Usually an interpreter must define each 
; built-in procedure individually.  We are "cheating" a little bit.

;You may want to enhance the prim-proc mechanism from the provided code so that a
;prim-proc knows how many arguments it is allowed to take, and it reports an error if the
;interpreted code attempts to apply it with an incorrect number of arguments. 
(define apply-prim-proc
  (lambda (prim-proc args)
    (case prim-proc
      ;take in two args
      [(+) (lengthCheck args 2 '+ (+ (1st args) (2nd args)))]
      [(-) (lengthCheck args 2 '- (- (1st args) (2nd args)))]
      [(*) (lengthCheck args 2 '* (* (1st args) (2nd args)))]
      [(/) (lengthCheck args 2 '/ (/ (1st args) (2nd args)))]
      [(=) (lengthCheck args 2 '= (= (1st args) (2nd args)))]
      [(<) (lengthCheck args 2 '< (< (1st args) (2nd args)))]
      [(<=) (lengthCheck args 2 '<= (<= (1st args) (2nd args)))]
      [(>) (lengthCheck args 2 ' (> (1st args) (2nd args)))]
      [(>=) (>= (1st args) (2nd args))]
      [(eq?) (lengthCheck args 2 'eq? (eq? (1st args) (2nd args)))]
      [(equal?) (lengthCheck args 2 'equal? (equal? (1st args) (2nd args)))]
      [(assq) (lengthCheck args 2 'assq (assq (1st args) (2nd args)))] ;searches through the car of each element of a list, and returns the element that matches
      
      ;take in one arg
      [(add1) (lengthCheck args 1 'add1 (+ (1st args) 1))]
      [(add1) (+ (1st args) 1)]
      [(add1) (lengthCheck args 1 'add1 (+ (1st args) 1))]
      [(sub1) (lengthCheck args 1 'sub1 (- (1st args) 1))]
      [(zero?) (lengthCheck args 1 'zero? (equal? (1st args) 0))]
      [(null?) (lengthCheck args 1 'null? (null? (1st args)))]
      [(not) (lengthCheck args 1 'not (not (1st args)))]
      ;
      [(list?) (lengthCheck args 1 'list? (list? (1st args)))]
      [(pair?) (lengthCheck args 1 'pair? (pair? (1st args)))]
      [(procedure?) (lengthCheck args 1 'procedure? (procedure? (1st args)))]
      [(number?) (lengthCheck args 1 'number? (number? (1st args)))]
      [(vector?) (lengthCheck args 1 'vector? (vector? (1st args)))]
      [(symbol?) (lengthCheck args 1 'symbol? (symbol? (1st args)))]
      [(atom?) (lengthCheck args 1 'atom? (if (or (number? (1st args)) (symbol? (1st args)) (string? (1st args)))
                                              #t
                                              #f))]  ;Determines whether or not a value is a number, a symbol, or a string.
      ;
      [(list->vector) (lengthCheck args 1 'list->vector (list->vector (1st args)))]
      [(vector->list) (lengthCheck args 1 'vector->list (vector->list (1st args)))]
      ;
      [(length) (lengthCheck args 1 'length (length 1st args))]
      [(display) (lengthCheck args 1 'display (display 1st args))]
         
      ;???      
      [(cons) (cons (1st args) (2nd args))]
      [(car) (car (1st args))]
      [(cdr) (cdr (1st args))]
      [(caar) (caar (1st args))]
      [(cadr) (cadr (1st args))]
      [(cdar) (cdar (1st args))]
      [(cddr) (cddr (1st args))]
      [(caaar) (caaar (1st args))]
      [(caadr) (caadr (1st args))]
      [(cadar) (cadar (1st args))]
      [(cdaar) (cdaar (1st args))]
      [(caddr) (caddr (1st args))]
      [(cdadr) (cdadr (1st args))]
      [(cddar) (cddar (1st args))]
      [(cdddr) (cdddr (1st args))]

      ;variable number of args
      [(list) (append args '())]
      [(vector) (vector->immutable-vector (list->vector args))]
      [(make-vector) (list->vector args)]
      [(vector-ref) (vector-ref (1st args) (2nd args))]
      [(vector-set!) (vector->list (vector-set! (1st args) (2nd args) (3rd args)))]
                       

      ;no args
      [(newline) (newline)] ;returns a nasty #void :(((
  
      [else (error 'apply-prim-proc 
                   "Bad primitive procedure name: ~s" 
                   prim-proc)])))

;helper method that also checks if the correct number of args was inputted with a command
(define lengthCheck
  (lambda (args argNum myProc primProcCode)
    (if (equal? (length args) argNum)
        primProcCode
        (error 'apply-prim-proc "Proc (~s) only accepts ~s args" myProc argNum))))
                  
                  
(define rep      ; "read-eval-print" loop.
  (lambda ()
    (display "--> ")
    ;; notice that we don't save changes to the environment...
    (let ([answer (top-level-eval (parse-exp (read)))])
      ;; TODO: are there answers that should display differently?
      (pretty-print answer) (newline)
      (rep))))  ; tail-recursive, so stack doesn't grow.

(define eval-one-exp
  (lambda (x)
    (top-level-eval (parse-exp x))))
