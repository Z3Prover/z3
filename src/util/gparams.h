/*++
Copyright (c) 2012 Microsoft Corporation

Module Name:

    gparams.h

Abstract:

    Global parameter management.

Author:

    Leonardo (leonardo) 2012-11-29

Notes:

--*/
#pragma once

#include "util/params.h"

class gparams {
    struct imp;
    static imp * g_imp; 
public:
    typedef default_exception exception;

    static std::string& g_buffer();


    /**
       \brief Reset all global and module parameters.
    */
    static void reset();

    /**
       \brief Set a global parameter \c name with \c value.
       
       The name of parameter can be composed of characters [a-z][A-Z], digits [0-9], '-' and '_'. 
       The character '.' is a delimiter (more later).
       
       The parameter names are case-insensitive. The character '-' should be viewed as an "alias" for '_'.
       Thus, the following parameter names are considered equivalent: "auto-config"  and "AUTO_CONFIG".
       
       This function can be used to set parameters for a specific Z3 module.
       This can be done by using <module-name>.<parameter-name>.
       For example:
       set_global_param('pp.decimal', 'true')
       will set the parameter "decimal" in the module "pp" to true.
       
       An exception is thrown if the parameter name is unknown, or if the value is incorrect.
    */
    static void set(char const * name, char const * value);
    static void set(symbol const & name, char const * value);
    
    /**
       \brief Auxiliary method used to implement get-option in SMT 2.0 front-end.
       
       If the parameter is not set, then it just returns 'default'.

       An exception is thrown if the parameter name is unknown.
    */
    static std::string get_value(char const * name);
    static std::string get_value(symbol const & name);

    /**
       \brief Return true and store the value of the parameter in \c value if it was set
       explicitly. The value can be passed back to \c set to restore it.
    */
    static bool get_explicit_value(char const * name, std::string & value);

    /**
       \brief Remove an explicitly set value, so that the parameter uses its default again.
    */
    static void unset(char const * name);
    
    /**
       \brief Register additional global parameters.
    */
    static void register_global(param_descrs & d);

    /**
       \brief Register parameter descriptions for a Z3 module.
       The parameters of a given Z3 module can only be set using #set_global_param if
       they are registered in this module using this function.
    */

    typedef param_descrs* (*lazy_descrs_t)(void);
    static void register_module(char const* module_name, lazy_descrs_t get_descrs);

    /**
       \brief Self-registration nodes used by Z3_DEFINE_MODULE_PARAMS / Z3_REGISTER_MODULE_PARAMS /
       Z3_REGISTER_GLOBAL_PARAMS (see util/params.h). Each is instantiated as an `inline` global
       directly in a module's header; its constructor prepends itself to one of the two
       program-wide lists below. This is safe regardless of static-initialization order across
       translation units: appending only touches this list's own head pointer (itself
       zero-initialized before any dynamic initialization runs, since nullptr is a constant
       initializer), and the lists are only ever walked lazily on first actual parameter lookup
       -- long after every translation unit's static initializers have run.
    */
    struct module_registration {
        char const * module_name;
        lazy_descrs_t get_descrs;
        char const * descr; // nullptr if the module has no description
        module_registration * next;
        module_registration(char const * module_name, lazy_descrs_t get_descrs, char const * descr);
    };
    struct global_registration {
        typedef void (*collect_descrs_t)(param_descrs &);
        collect_descrs_t collect;
        global_registration * next;
        explicit global_registration(collect_descrs_t collect);
    };

    /**
       \brief Self-registration node for a function that checks the value of a module parameter
       when it is set by gparams::set. The function throws an exception if the value is not valid;
       the parameter is then not updated. The node is registered in the same way as the nodes above.
    */
    struct validator_registration {
        typedef void (*validate_t)(char const * value);
        char const * module_name;
        char const * param_name;
        validate_t validate;
        validator_registration * next;
        validator_registration(char const * module_name, char const * param_name, validate_t validate);
    };

private:
    static module_registration * g_module_registrations;
    static global_registration * g_global_registrations;
    static validator_registration * g_validator_registrations;
public:

    /**
       \brief Add a (small) description to the given module.
    */
    static void register_module_descr(char const * module_name, char const * descr);

    /**
       \brief Retrieves the parameters associated with the given module.
       
       Example:
       // The following command sets the parameter "decimal" in the module "pp" to true.
       set_global_param("pp.decimal", "true");
       ... 
       // The following command will return  the global parameters that were set for the module "pp".
       // In this example "p" will contain "decimal" -> true after executing this function.
       params_ref const & p = get_module_params("pp")
    */
    static params_ref get_module(char const * module_name);

    /**
       \brief Add the descriptions of the parameters of the given module to \c r.
       Nothing is added if the module is unknown. Must not be called from a function
       that registers parameter descriptions: those run under the gparams lock.
    */
    static void collect_module_param_descrs(char const * module_name, param_descrs & r);
    /**
       \brief Return the global parameter set (i.e., parameters that are not associated with any particular module).
    */

    static params_ref const& get_ref();

    /**
       \brief Dump information about available parameters in the given output stream.
    */
    static void display(std::ostream & out, unsigned indent = 0, bool smt2_style=false, bool include_descr=true);
    
    // Auxiliary APIs for better command line support
    static void display_modules(std::ostream & out);
    static void display_updated_parameters(std::ostream& out, params_ref const& p);
    static void display_module(std::ostream & out, char const * module_name);
    static void display_module_markdown(std::ostream & out, char const * module_name);
    static void display_parameter(std::ostream & out, char const * name);

    static param_descrs const& get_global_param_descrs();

    /**
       \brief Initialize the global parameter management module.

       Remark: I set a priority in the initialization, because this module must be initialized
       after the core modules such as symbol.
    */
    static void init();

    /**
       \brief Finalize the global parameter management module.
    */
    static void finalize();
};

Z3_ADD_INITIALIZER(gparams, gparams::init, 1);
Z3_ADD_FINALIZER(gparams, gparams::finalize);



